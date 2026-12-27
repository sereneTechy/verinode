# VeriNode Compiler (`verinodec`)

A capability-enforced, SMT-verified graph compiler that lowers JSON AST graphs into standalone, zero-dependency C binaries (`Nucleus C`) with Z3-checked memory-safety guards.

## Architecture

`VeriNodeCompiler.py` compiles an AST graph through four fail-closed stages:

1. **Schema & Capability Validation (`validate_graph`):** Enforces strict key allowlists, bounds limits, C identifier collision checks, and capability-to-effect policies.
2. **SMT Verification (`verify_with_z3`):** Uses `z3-solver` to prove that the emitted runtime guards keep every buffer store within `[0 .. buffer_size - 1]` and `[min_val .. max_val]` across all `int32` inputs, and verifies non-vacuity.
3. **Nucleus C Lowering (`lower_to_nucleus_c`):** Emits standalone C99 source code with static arena allocation and stripped syscalls for ungranted capabilities.
4. **Native Compilation & Packaging (`compile_native`):** Compiles with `gcc` or `clang` (`-O2 -Wall -Wextra -Werror`) and writes a SHA-256 attested `.vpkg.json` artifact.

> **Honesty Note:** The attestation fingerprint (`vnode-<hash>`) records the canonical AST hash and static checks passed. Z3 proves that the *emitted guard* preserves memory bounds and value ranges; it does not prove arbitrary functional correctness.

## Quickstart

### Prerequisites
- Python 3.10+
- `gcc` or `clang` on `PATH`

### Install & Run
```bash
pip install -r requirements.txt
python VeriNodeCompiler.py
```

## License
Apache-2.0 — see [LICENSE](LICENSE).
