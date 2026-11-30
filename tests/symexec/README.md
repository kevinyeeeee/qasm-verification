# Symbolic execution audit suite

Run from the repository root:

```sh
cabal test symexec-audit --test-show-details=direct
```

This is a strict correctness suite: existing defects make it fail. To collect all
results while returning success for the inventory operation:

```sh
cabal test symexec-audit --test-options=--inventory --test-show-details=direct
```

Select fixtures by filename prefix, for example:

```sh
cabal test symexec-audit --test-options='right-shift unsigned-wrap' --test-show-details=direct
```

`programs/` contains 176 standalone OpenQASM 3.0 programs. They use legal language
features, including features that this frontend rejects. Every value read is
initialized or supplied through an `input` declaration. Quantum experiments reset
their qubits before use. No expectation relies on a signed arithmetic overflow,
a division by zero, an invalid index, a zero range step, or an undefined initial
state. Integer comparisons include 490 explicit boundary assertions across signed
and unsigned four-bit values. The intended types and oracles were checked against
the specification; a second independent OpenQASM implementation was not run.

Each `// expect NAME KIND VALUE` comment is an independent oracle. Supported kinds
are `integer`, `bool`, `float`, and `complex` (real and imaginary components).
Floats use a relative/absolute tolerance of 1e-10. The internal representation of
an angle is currently a float, so angle tests use a numerical oracle too.
`// heap-consistent` additionally checks density-heap output dimension consistency.
The symbolic-float conversion fixture deliberately requires successful execution
without a numeric oracle; its result depends on a measurement.

The runner parses, translates, and typechecks each source before executing it.
It forces the elaborated AST and complete resulting environment so lazy exceptions
cannot masquerade as passes, catches exceptions, and gives each program five seconds. It reports:

- `PASS`: all specified observations matched.
- `WRONG`: an observation or explicit heap invariant failed.
- `CRASH`: execution raised an exception.
- `FRONTEND`: parsing, translation, or typechecking rejected or crashed on the source.
- `TIMEOUT`: the bounded phase did not complete.

Normally, a symbolic value matches a concrete oracle only if its polynomial or
bit representation is constant. Selected reset-initialized fixtures instead use
`// exact-density-oracle`: exact path summation checks the observed bit has unit
probability, including when simplification leaves a constrained symbolic result.
The oracle uses a zero initial density matrix basis state and requires a
consistent heap output header; it no longer repairs the original header defect. These are deterministic circuit identities; the suite
does not sample probabilities or prove general density-operator equivalence. A `PASS` is scoped
to the stated observation, not a proof of the entire final environment. The
separate heap-invariant fixture detects a malformed heap even after an otherwise
correct first measurement.

`RESULTS.txt` preserves the initial inventory; `CURRENT-RESULTS.txt` records the
latest 2026-11-16 retest. Neither is an allowed-failure baseline.
`AUDIT.md` ranks root causes, distinguishes reproduced errors from static risks,
and describes remaining coverage limits. Gate declaration tests cover unused,
empty, parameterized, nested, controlled, and broadcast gates. Their current
failures remain visible; they are not skipped or marked as expected success.

Eight `mixed-arithmetic-*` follow-up fixtures cover item 6's stop-gap fix. Run:

```sh
cabal test symexec-audit --test-options='mixed-arithmetic' --test-show-details=direct
```

Their bitstring initializers exercise the symbolic representation even when the
value is known. They vary both declared operand widths and which operand uses
that representation; every source is typechecked before execution. The original
measurement-based `symbolic-unsigned-subtract` remains in the suite.

The 38 `corner-*` fixtures target provisional fixes for findings 2, 6, 9, 10,
11, and 13, plus heap/frame rewriting. They cover signed extrema and cast
representations, high-bit and whole-register assignments, conditional writes,
block constants, nested procedure calls, rotation directions, and controlled
full-turn phases. Run them with:

```sh
cabal test symexec-audit --test-options='--inventory corner-' --test-show-details=direct
```

The control-flow fixtures remain in the strict suite; findings 3 and 15 are P2
by the user's requested priority. A failing full-suite exit is still expected.

Latest retest: 134 PASS, 6 WRONG, 19 CRASH, 17 FRONTEND, 0 TIMEOUT across 176
programs. The latest P1/P2/frontend lists are at the top of `AUDIT.md`; older
sections preserve the audit history.

Two additional fixtures preserve the final P1 regressions (both now pass):
`cast-negative-bit-register-use` checks popcount and bitstring equality after a
negative int-to-bit-register cast, and `bit-guarded-concrete-high-index` checks a
conditional indexed write into a concrete zero register.

All covered P1 issues pass as of the final 2026-11-16 retest. The full strict
suite still fails on recorded P2 limitations and frontend blockers. Finding 6's
stop-gap designation remains; passing the current corpus is not a general proof.
