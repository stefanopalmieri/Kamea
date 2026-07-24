<p align="center">
  <img src="melencolia.png" width="250" alt="Albrecht Dürer — Melencolia I (1514)" />
</p>
<p align="center"><sub>In loving memory of Boba</sub></p>

# Kamea (historical): the Ψ-16 compiled reflective tower

This repository is the original home of the Kamea project. Its theory
and its machine have moved to successor repositories; what remains
here is the piece with no counterpart elsewhere — the **Ψ-16 compiled
reflective tower demo** — plus this repo's history, which is the
project's fossil record.

## Where the project lives now

| What | Where |
|---|---|
| The mathematics: independence theorems (S/D/C), the two walls, sorted magmas, homoiconic introspection, the derived N=8 table, the certified machine semantics (~390 Lean theorems, zero `sorry`) | [finite-magma-independence](https://github.com/stefanopalmieri/finite-magma-independence) |
| The certified machine: a Rust CESK core transliterated from the Lean semantics and differentially tested against it, with a REPL, `syntax-rules`, and a prelude | [kamea-machine](https://github.com/stefanopalmieri/kamea-machine) |
| The performance lineage: Scheme → Rust AOT compilation over a Cayley table | [wispy-table](https://github.com/stefanopalmieri/wispy-table) · [wispy-vm](https://github.com/stefanopalmieri/wispy-vm) · wispy-compile |

The Lean development that used to live here (the Ψ-16 theorems, the
categorical framing, the axiom searches) was the ancestor of the
finite-magma-independence formalization and is superseded by it —
including a deliberate theory change: the Branch and Y enrichments
were removed after the walls showed what a table can and cannot
carry. Everything removed from the working tree is preserved at the
tag [`pre-trim-2026-07`](../../tree/pre-trim-2026-07).

## What remains here: the tower demo

A three-level reflective tower — meta-circular CPS evaluator,
continuation reification, runtime branch swap — running on the
16-element Ψ table and compiling to a single native binary in 2.2 ms
(~20,000× the interpreted speed; cons-heavy workloads competitive
with hand-written C).

- `psi_lisp.py` — Ψ-Lisp → Ψ∗ transpiler (McCarthy 1960 conventions)
- `psi_supercompile.py` / `psi_transpile.py` — partial evaluator and
  C/Rust code generators
- `psi_runtime.{h,rs}`, `psi_runtime_c.h`, `psi_runtime_f.rs` —
  minimal runtimes for compiled output
- `examples/` — `psi_metacircular.lisp` (defunctionalized CPS
  evaluator), `psi_reflective_tower.lisp`, `psi_self_simulator.lisp`,
  Futamura projections, and friends
- `kamea-rs/` — Rust interpreter and the WASM browser debugger
  (`psi-web`)
- `benchmarks/`, `bench_c_interop.py` — the performance story
- `docs/` — the demo's documentation: `technical_overview.md` (the Ψ
  framework this demo runs on), `continuation_protocol.md`,
  `transpiler_gaps.md`, `related_work.md` (reflective towers)
- `TOWER_PROMPT.md`, `RUST_PROMPT.md` — the build briefs the demo and
  emulator were grown from

## Running it

```bash
# Interpret the tower
python3 psi_lisp.py examples/psi_metacircular.lisp examples/psi_reflective_tower.lisp
# or: kamea-rs/target/release/kamea run examples/psi_metacircular.lisp examples/psi_reflective_tower.lisp

# Compile the tower to a native binary (Rust backend)
python3 psi_transpile.py --target rust \
  examples/psi_metacircular.lisp examples/psi_reflective_tower.lisp > /tmp/tower.rs
rustc -O -o /tmp/tower /tmp/tower.rs && /tmp/tower

# Supercompile + C backend
python3 psi_supercompile.py examples/psi_counter_known.psi > /tmp/opt.psi
python3 psi_transpile.py /tmp/opt.psi > /tmp/counter.c
```

See `docs/transpiler_gaps.md` for transpiler details and
`docs/continuation_protocol.md` for the tower's continuation
protocol.
