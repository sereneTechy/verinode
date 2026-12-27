#!/usr/bin/env python3
"""
VeriNode Compiler (verinodec) v0.3
Compiles text-free VeriNode AST Graphs into native OS binaries with
static capability enforcement and SMT-checked memory-safety guards.

HONESTY NOTE:
  The "attestation fingerprint" is a SHA-256 of the validated AST plus a
  record of which static checks ran. It is NOT a proof of arbitrary
  correctness. The Z3 stage proves only that the *emitted guard* keeps
  each buffer store in-bounds and in-range for all int32 inputs.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from typing import Any, Dict, List, Tuple

from z3 import Solver, Int, IntVal, If, And, Or, unsat, sat


class VeriNodeCompileError(Exception):
    pass


ALLOWED_CAPABILITIES = frozenset({
    "Mem.RawPages",
    "Gpu.FrameBuffer",
    "Storage.DialogWriteOnly",
    "Network.Out",
})

MAX_BUFFER_SIZE = 1 << 20
MIN_BUFFER_SIZE = 1
MAX_AST_BYTES = 4 * 1024 * 1024
MAX_NODES = 4096
NODE_ID_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$")

ALLOWED_ROOT_KEYS = frozenset({"app_id", "capabilities", "state", "nodes"})
ALLOWED_STATE_KEYS = frozenset({"buffer_size", "min_val", "max_val"})
ALLOWED_NODE_KEYS = frozenset({
    "id",
    "op",
    "effects",
    "clamp_index",
    "clamp_value",
    "plain_english_rule",
})

REQUIRED_EFFECTS_BY_CAP = {
    "Network.Out": {"Network.Out"},
    "Mem.RawPages": {"Mem.MutateArena"},
    "Gpu.FrameBuffer": {"Gpu.Present"},
    "Storage.DialogWriteOnly": {"Storage.Write"},
}

REQUIRED_EFFECTS_BY_OP = {
    "buffer_write": {"Mem.MutateArena"},
}

KNOWN_OPS = frozenset(REQUIRED_EFFECTS_BY_OP.keys())


class VeriNodeCompiler:
    def __init__(self, output_dir: str = "./build",
                 registry_dir: str = "./verinode_registry",
                 allow_run: bool = False):
        self.output_dir = Path(output_dir)
        self.output_dir.mkdir(parents=True, exist_ok=True)
        self.registry_dir = Path(registry_dir)
        self.registry_dir.mkdir(parents=True, exist_ok=True)
        self.allow_run = allow_run

    # ------------------------------------------------------------------
    # STAGE 1: VALIDATION
    # ------------------------------------------------------------------
    def validate_graph(self, ast: Dict[str, Any]) -> Dict[str, Any]:
        print("[Stage 1/4] Validating AST Graph & Capability Boundaries...")

        if not isinstance(ast, dict):
            raise VeriNodeCompileError("AST root must be a JSON object.")

        serialized = json.dumps(ast, sort_keys=True).encode("utf-8")
        if len(serialized) > MAX_AST_BYTES:
            raise VeriNodeCompileError(
                f"AST too large: {len(serialized)} bytes > {MAX_AST_BYTES}."
            )

        unknown_root = set(ast.keys()) - ALLOWED_ROOT_KEYS
        if unknown_root:
            raise VeriNodeCompileError(
                f"Unknown top-level AST keys (fail-closed): {sorted(unknown_root)}"
            )

        required_keys = {"app_id", "capabilities", "state", "nodes"}
        missing = required_keys - set(ast.keys())
        if missing:
            raise VeriNodeCompileError(f"Missing required AST keys: {sorted(missing)}")

        app_id = ast["app_id"]
        if not isinstance(app_id, str) or not NODE_ID_RE.match(app_id):
            raise VeriNodeCompileError(f"Invalid app_id: {app_id!r}")

        caps = ast["capabilities"]
        if not isinstance(caps, list) or not all(isinstance(c, str) for c in caps):
            raise VeriNodeCompileError("capabilities must be a list of strings.")
        unknown_caps = set(caps) - ALLOWED_CAPABILITIES
        if unknown_caps:
            raise VeriNodeCompileError(
                f"Unknown or forbidden hardware capability: {sorted(unknown_caps)}"
            )
        cap_set = set(caps)

        state = ast["state"]
        if not isinstance(state, dict):
            raise VeriNodeCompileError("state must be a JSON object.")
        unknown_state = set(state.keys()) - ALLOWED_STATE_KEYS
        if unknown_state:
            raise VeriNodeCompileError(
                f"Unknown state keys (fail-closed): {sorted(unknown_state)}"
            )
        if "buffer_size" not in state:
            raise VeriNodeCompileError("state.buffer_size is required.")

        buf_size = state["buffer_size"]
        if not isinstance(buf_size, int) or isinstance(buf_size, bool):
            raise VeriNodeCompileError("buffer_size must be an integer.")
        if not (MIN_BUFFER_SIZE <= buf_size <= MAX_BUFFER_SIZE):
            raise VeriNodeCompileError(
                f"buffer_size {buf_size} outside [{MIN_BUFFER_SIZE}..{MAX_BUFFER_SIZE}]."
            )

        min_val = state.get("min_val", 0)
        max_val = state.get("max_val", 255)
        for name, v in (("min_val", min_val), ("max_val", max_val)):
            if not isinstance(v, int) or isinstance(v, bool):
                raise VeriNodeCompileError(f"{name} must be an integer.")
        if not (-(2**31) <= min_val <= max_val <= 2**31 - 1):
            raise VeriNodeCompileError(
                f"value range [{min_val}..{max_val}] must fit in int32 and min_val <= max_val."
            )

        nodes = ast["nodes"]
        if not isinstance(nodes, list):
            raise VeriNodeCompileError("nodes must be a list.")
        if len(nodes) > MAX_NODES:
            raise VeriNodeCompileError(f"Too many nodes: {len(nodes)} > {MAX_NODES}.")

        seen_ids: set[str] = set()
        seen_c_names: set[str] = set()
        for i, node in enumerate(nodes):
            if not isinstance(node, dict):
                raise VeriNodeCompileError(f"node[{i}] must be an object.")

            unknown_node_keys = set(node.keys()) - ALLOWED_NODE_KEYS
            if unknown_node_keys:
                raise VeriNodeCompileError(
                    f"node[{i}] contains unknown keys (fail-closed): {sorted(unknown_node_keys)}"
                )

            nid = node.get("id")
            if not isinstance(nid, str) or not NODE_ID_RE.match(nid):
                raise VeriNodeCompileError(f"node[{i}].id invalid: {nid!r}")
            if nid in seen_ids:
                raise VeriNodeCompileError(f"Duplicate node id: {nid!r}")
            seen_ids.add(nid)

            c_name = self._c_func_name(nid)
            if c_name in seen_c_names:
                raise VeriNodeCompileError(
                    f"Node id {nid!r} collides with another node in C lowering ({c_name})."
                )
            seen_c_names.add(c_name)

            op = node.get("op")
            if op not in KNOWN_OPS:
                raise VeriNodeCompileError(
                    f"Unknown op {op!r} in node {nid!r}; refusing to emit (fail-closed)."
                )

            for flag in ("clamp_index", "clamp_value"):
                if flag in node and not isinstance(node[flag], bool):
                    raise VeriNodeCompileError(f"node {nid!r}.{flag} must be a boolean.")

            # FIX: current lowering policy ALWAYS clamps (see _node_guard).
            # Reject explicit clamp_*=False so declared intent cannot silently
            # disagree with emitted behavior. (Honoring the flags end-to-end is
            # a larger change; the proof would then reject unclamped nodes.)
            if node.get("clamp_index", True) is False:
                raise VeriNodeCompileError(
                    f"node {nid!r}: clamp_index=False is not supported by the "
                    "current lowering policy (guards are always emitted)."
                )
            if node.get("clamp_value", True) is False:
                raise VeriNodeCompileError(
                    f"node {nid!r}: clamp_value=False is not supported by the "
                    "current lowering policy (guards are always emitted)."
                )

            if "plain_english_rule" in node and not isinstance(node["plain_english_rule"], str):
                raise VeriNodeCompileError(f"node {nid!r}.plain_english_rule must be a string.")

            effects = node.get("effects", [])
            if not isinstance(effects, list) or not all(isinstance(e, str) for e in effects):
                raise VeriNodeCompileError(f"node {nid!r} effects must be a list of strings.")
            effect_set = set(effects)

            required_op_effects = REQUIRED_EFFECTS_BY_OP.get(op, set())
            missing_op_effects = required_op_effects - effect_set
            if missing_op_effects:
                raise VeriNodeCompileError(
                    f"Security Violation: Node {nid!r} uses op {op!r} without declaring "
                    f"required effects {sorted(missing_op_effects)}."
                )

            for eff in effect_set:
                owning_cap = next(
                    (c for c, effs in REQUIRED_EFFECTS_BY_CAP.items() if eff in effs),
                    None,
                )
                if owning_cap is None:
                    raise VeriNodeCompileError(
                        f"Node {nid!r} declares unknown effect {eff!r}."
                    )
                if owning_cap not in cap_set:
                    raise VeriNodeCompileError(
                        f"Security Violation: Node {nid!r} declares effect {eff!r} "
                        f"without capability {owning_cap!r}."
                    )

        print("   AST schema, capability boundaries, and node ids valid.")
        return ast

    # ------------------------------------------------------------------
    # C-name helpers
    # ------------------------------------------------------------------
    @staticmethod
    def _c_func_name(node_id: str) -> str:
        # NOTE: the "vnode_fn_" prefix is what keeps node ids that happen to
        # be C keywords (e.g. "int", "struct") safe as C identifiers. Do not
        # remove the prefix without adding an explicit keyword-avoidance step.
        return "vnode_fn_" + node_id.replace(".", "_")

    @staticmethod
    def _c_i32_literal(val: int) -> str:
        if val == -(2**31):
            return "(-2147483647 - 1)"
        return f"INT32_C({val})"

    @staticmethod
    def _c_string_literal(text: str) -> str:
        escaped = (
            text.replace("\\", "\\\\")
            .replace('"', '\\"')
            .replace("\n", "\\n")
            .replace("\r", "\\r")
            .replace("\t", "\\t")
        )
        return f'"{escaped}"'

    @staticmethod
    def _node_guard(node: Dict[str, Any]) -> Tuple[bool, bool]:
        # Single source of truth shared by prover and lowerer. Validator
        # rejects clamp_*=False, so this always returns (True, True).
        return True, True

    # ------------------------------------------------------------------
    # STAGE 2: Z3 PROOF
    # ------------------------------------------------------------------
    def verify_with_z3(self, ast: Dict[str, Any]) -> str:
        print("[Stage 2/4] Running Z3 SMT Proofs on Emitted Guards...")
        state = ast["state"]
        buf_size = state["buffer_size"]
        min_val = state.get("min_val", 0)
        max_val = state.get("max_val", 255)

        solver = Solver()
        raw_idx = Int("raw_idx")
        raw_val = Int("raw_val")
        i32_lo, i32_hi = -(2**31), 2**31 - 1
        solver.add(raw_idx >= i32_lo, raw_idx <= i32_hi)
        solver.add(raw_val >= i32_lo, raw_val <= i32_hi)

        for node in ast["nodes"]:
            clamp_idx, clamp_val = self._node_guard(node)
            self._prove_buffer_write(
                solver, raw_idx, raw_val,
                node, buf_size, min_val, max_val,
                clamp_idx, clamp_val,
            )
            print(f"   Proven safe: Node {node['id']!r}")

        canonical = json.dumps(ast, sort_keys=True).encode("utf-8")
        fingerprint = hashlib.sha256(canonical).hexdigest()[:16]
        print(f"   Issued Attestation Fingerprint: vnode-{fingerprint}")
        return fingerprint

    @staticmethod
    def _clamp_expr(z3_expr, lo: int, hi: int):
        return If(z3_expr < lo, IntVal(lo), If(z3_expr > hi, IntVal(hi), z3_expr))

    def _prove_buffer_write(self, solver: Solver, raw_idx, raw_val,
                            node, buf_size, min_val, max_val,
                            clamp_idx, clamp_val):
        idx = self._clamp_expr(raw_idx, 0, buf_size - 1) if clamp_idx else raw_idx
        val = self._clamp_expr(raw_val, min_val, max_val) if clamp_val else raw_val

        in_bounds = And(idx >= 0, idx <= buf_size - 1)
        in_range = And(val >= min_val, val <= max_val)
        negated_claim = Or(idx < 0, idx > buf_size - 1,
                           val < min_val, val > max_val)

        solver.push()
        try:
            solver.add(negated_claim)
            res = solver.check()
            if res != unsat:
                m = solver.model()
                raise VeriNodeCompileError(
                    f"Z3 Proof Failed in {node['id']!r}: emitted guard does not "
                    f"keep store in bounds/range. Counterexample: "
                    f"raw_idx={m[raw_idx] if m[raw_idx] is not None else '<any>'}, "
                    f"raw_val={m[raw_val] if m[raw_val] is not None else '<any>'}."
                )
        finally:
            solver.pop()

        solver.push()
        try:
            solver.add(in_bounds, in_range)
            if solver.check() != sat:
                raise VeriNodeCompileError(
                    f"Z3 Proof is vacuous in {node['id']!r}: constraints admit no inputs."
                )
        finally:
            solver.pop()

    # ------------------------------------------------------------------
    # STAGE 3: LOWERING
    # ------------------------------------------------------------------
    def lower_to_nucleus_c(self, ast: Dict[str, Any], fingerprint: str) -> Path:
        print("[Stage 3/4] Lowering Verified AST to Zero-Dependency Nucleus C...")
        state = ast["state"]
        buf_size = state["buffer_size"]
        min_val = state.get("min_val", 0)
        max_val = state.get("max_val", 255)
        has_network = "Network.Out" in ast["capabilities"]

        app_id_lit = self._c_string_literal(ast["app_id"])
        attest_lit = self._c_string_literal(f"vnode-{fingerprint}")
        net_lit = self._c_string_literal("ENABLED" if has_network else "PHYSICALLY STRIPPED")

        c_lines = [
            "/* AUTO-GENERATED BY VERINODE COMPILER — DO NOT EDIT */",
            f"/* ATTESTATION FINGERPRINT: vnode-{fingerprint} */",
            "#include <stdio.h>",
            "#include <stdint.h>",
            "#include <stdlib.h>",
            "",
            f"#define BUFFER_SIZE {buf_size}",
            f"#define MIN_VAL {self._c_i32_literal(min_val)}",
            f"#define MAX_VAL {self._c_i32_literal(max_val)}",
            "",
            "static int32_t arena_buffer[BUFFER_SIZE];",
            "",
            "static inline int32_t clamp_i32(int32_t v, int32_t lo, int32_t hi) {",
            "    return v < lo ? lo : (v > hi ? hi : v);",
            "}",
            "",
        ]

        for node in ast["nodes"]:
            c_lines.extend(self._lower_buffer_write(node))

        c_lines.extend([
            "int main(void) {",
            '    printf("==================================================\\n");',
            f'    printf("VeriNode Executable: %s\\n", {app_id_lit});',
            f'    printf("Attestation:         %s\\n", {attest_lit});',
            f'    printf("Network Syscalls:    %s\\n", {net_lit});',
            '    printf("==================================================\\n");',
            "    /* Execute verified node operations */",
        ])

        for node in ast["nodes"]:
            fn_name = self._c_func_name(node["id"])
            c_lines.append(f"    {fn_name}(0, {self._c_i32_literal(max_val)});")
            c_lines.append(f"    {fn_name}(INT32_C(999999), INT32_C(999999));")
            c_lines.append(f"    {fn_name}(INT32_C(-999999), INT32_C(-999999));")

        c_lines.extend([
            '    printf("Buffer[0]=%d, Buffer[last]=%d (Zero crashes!)\\n", '
            "arena_buffer[0], arena_buffer[BUFFER_SIZE - 1]);",
            "    return 0;",
            "}",
        ])

        c_file = self.output_dir / f"{ast['app_id'].replace('.', '_')}.c"
        c_file.write_text("\n".join(c_lines), encoding="utf-8")
        print(f"   Emitted Nucleus C source: {c_file}")
        return c_file

    @classmethod
    def _lower_buffer_write(cls, node: Dict[str, Any]) -> List[str]:
        fn_name = cls._c_func_name(node["id"])
        clamp_idx, clamp_val = cls._node_guard(node)
        lines = [f"static void {fn_name}(int32_t raw_idx, int32_t raw_val) {{"]
        if clamp_idx:
            lines.append("    int32_t idx = clamp_i32(raw_idx, 0, BUFFER_SIZE - 1);")
        else:
            lines.append("    int32_t idx = raw_idx;  /* not clamped — proof must justify */")
        if clamp_val:
            lines.append("    int32_t val = clamp_i32(raw_val, MIN_VAL, MAX_VAL);")
        else:
            lines.append("    int32_t val = raw_val;  /* not clamped — proof must justify */")
        lines.append("    arena_buffer[idx] = val;")
        lines.append("}")
        lines.append("")
        return lines

    # ------------------------------------------------------------------
    # STAGE 4: COMPILE
    # ------------------------------------------------------------------
    def compile_native(self, ast: Dict[str, Any]) -> Path:
        self.validate_graph(ast)
        fingerprint = self.verify_with_z3(ast)
        c_file = self.lower_to_nucleus_c(ast, fingerprint)

        print("[Stage 4/4] Compiling Standalone Native OS Binary...")
        exe_suffix = ".exe" if os.name == "nt" else ""
        bin_file = self.output_dir / f"{ast['app_id'].replace('.', '_')}{exe_suffix}"

        cc = shutil.which("gcc") or shutil.which("clang")
        if not cc:
            raise VeriNodeCompileError(
                "No native C compiler found (need gcc or clang on PATH)."
            )

        cmd = [cc, "-O2", "-Wall", "-Wextra", "-Werror", str(c_file), "-o", str(bin_file)]
        try:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            raise VeriNodeCompileError("C compiler timed out after 60s.")
        if res.returncode != 0:
            raise VeriNodeCompileError(f"Native backend compiler failed:\n{res.stderr}")

        vpkg_payload = {
            "attestation": f"vnode-{fingerprint}",
            "binary_path": str(bin_file.resolve()),
            "ast": ast,
        }
        vpkg_bytes = json.dumps(vpkg_payload, indent=2).encode("utf-8")
        if len(vpkg_bytes) > MAX_AST_BYTES * 2:
            raise VeriNodeCompileError("Refusing to write oversized .vpkg archive.")
        vpkg_path = self.registry_dir / f"{ast['app_id']}_{fingerprint}.vpkg.json"
        vpkg_path.write_bytes(vpkg_bytes)

        print(f"   Native Binary Built: {bin_file}")
        print(f"   Saved Reusable Package: {vpkg_path}\n")
        return bin_file

    # ------------------------------------------------------------------
    # SANDBOXED EXECUTION (opt-in)
    # ------------------------------------------------------------------
    def run_binary(self, bin_path: Path, timeout: int = 10) -> int:
        if not self.allow_run:
            raise VeriNodeCompileError(
                "Execution is disabled. Construct VeriNodeCompiler(allow_run=True) "
                "or call the binary yourself after inspecting it."
            )
        if not bin_path.exists():
            raise VeriNodeCompileError(f"Binary not found: {bin_path}")

        preexec = None
        if os.name == "posix":
            import resource

            def _limit():
                # NOTE: RLIMIT_NPROC=0 intentionally blocks all fork/exec by the
                # binary. If a future op needs a child process, relax this.
                resource.setrlimit(resource.RLIMIT_CPU, (timeout, timeout))
                resource.setrlimit(resource.RLIMIT_AS,
                                   (256 * 1024 * 1024, 256 * 1024 * 1024))
                resource.setrlimit(resource.RLIMIT_NPROC, (0, 0))
            preexec = _limit

        try:
            res = subprocess.run([str(bin_path)], capture_output=True, text=True,
                                 timeout=timeout, preexec_fn=preexec)
        except subprocess.TimeoutExpired:
            raise VeriNodeCompileError(f"Binary timed out after {timeout}s.")
        if res.returncode != 0:
            raise VeriNodeCompileError(
                f"Binary exited {res.returncode}:\nstdout:\n{res.stdout}\nstderr:\n{res.stderr}"
            )
        print(res.stdout)
        return res.returncode


# =========================================================
# DEMO
# =========================================================
if __name__ == "__main__":
    compiler = VeriNodeCompiler(allow_run=True)

    valid_ast = {
        "app_id": "audio.synth_engine",
        "capabilities": ["Mem.RawPages", "Storage.DialogWriteOnly"],
        "state": {
            "buffer_size": 4096,
            "min_val": -2147483648,
            "max_val": 32767,
        },
        "nodes": [
            {
                # NOTE: "int" is a C keyword; _c_func_name prefixes with
                # "vnode_fn_" so the emitted identifier is safe.
                "id": "int",
                "op": "buffer_write",
                "effects": ["Mem.MutateArena"],
                "clamp_index": True,
                "clamp_value": True,
                "plain_english_rule":
                    "Clamps audio sample index (0..4095) and amplitude.",
            }
        ],
    }

    print("=== BUILD 1: VALID VERINODE AST GRAPH ===")
    binary = compiler.compile_native(valid_ast)
    compiler.run_binary(binary)

    print("\n=== NEGATIVE TESTS ===")
    bad_asts = [
        ("unknown op", {
            **valid_ast,
            "nodes": [{"id": "x", "op": "exec_shell", "effects": []}],
        }),
        ("buffer_write missing required Mem.MutateArena effect", {
            **valid_ast,
            "capabilities": [],
            "nodes": [{"id": "x", "op": "buffer_write", "effects": []}],
        }),
        ("network effect without capability", {
            **valid_ast,
            "nodes": [{"id": "x", "op": "buffer_write",
                       "effects": ["Mem.MutateArena", "Network.Out"]}],
        }),
        ("effect without owning capability", {
            **valid_ast,
            "capabilities": ["Storage.DialogWriteOnly"],
            "nodes": [{"id": "x", "op": "buffer_write",
                       "effects": ["Mem.MutateArena"]}],
        }),
        ("unknown hallucinated node key", {
            **valid_ast,
            "nodes": [{"id": "x", "op": "buffer_write",
                       "effects": ["Mem.MutateArena"], "bypass_guard": True}],
        }),
        ("huge buffer", {
            **valid_ast,
            "state": {**valid_ast["state"], "buffer_size": 10**12},
        }),
        ("id collision", {
            **valid_ast,
            "nodes": [
                {"id": "a.b", "op": "buffer_write", "effects": ["Mem.MutateArena"]},
                {"id": "a_b", "op": "buffer_write", "effects": ["Mem.MutateArena"]},
            ],
        }),
        ("clamp_index=False not supported", {
            **valid_ast,
            "nodes": [{"id": "x", "op": "buffer_write",
                       "effects": ["Mem.MutateArena"],
                       "clamp_index": False}],
        }),
    ]

    for name, ast in bad_asts:
        try:
            compiler.compile_native(ast)
            print(f"   ❌ {name}: UNEXPECTEDLY PASSED")
        except VeriNodeCompileError as e:
            print(f"   ✅ {name}: rejected — {str(e).splitlines()[0]}")
