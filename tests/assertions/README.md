# Uncomputation assertion regressions

Run from the repository root:

```sh
cabal test assertion-regression --test-show-details=direct
cabal test assertion-regression --test-options='silq- unqomp-' --test-show-details=direct
python3 tests/assertions/standalone.py
```

For the same resource limits used by the simulation experiments:

```sh
scripts/limited-run.sh cabal +RTS -N1 -RTS test -j1 assertion-regression --test-show-details=direct
```

The suite has 11 standalone OpenQASM 3 programs with 24 veriQASM `@assert`
annotations: 14 true assertions and 10 intentionally false assertions. A false
assertion is a successful regression check only when the checker rejects it.
Each `// expect-assert true|false LABEL` describes the next assertion, in source
order. Every annotation attaches to `barrier;`, an operation with no state
effect. Joint points-to assertions use the explicit qubit order on their left
side; products in ket bits are AND and sums of bits are XOR. Specification
`exp(p)` denotes `exp(i*pi*p)`, so `exp(a*b)` is a conditional sign change.

## Coverage and research provenance

These are small, hand-derived circuit adaptations, not imported source files
or reproductions of the papers' full benchmarks.

- `copy-uncompute`: compute/copy/uncompute on a coherent input; reject a claim
  that the entangled temporary is already zero.
- `silq-phase-oracle`: instantiate Silq's Grover predicate with `f(a,b)=a*b`;
  check both garbage removal and retention of the intended phase.
- `silq-non-qfree`: specialize Silq's `nonQfree` example to zero inputs;
  `H; CX; H` cannot erase a temporary after it controls an output change.
  Both Silq cases come from the authors' [overview of uncomputation and its
  pitfalls](https://silq.ethz.ch/overview).
- `unqomp-adder`: translate the [Unqomp README's adder
  example](https://github.com/eth-sri/Unqomp#start-programming) into explicit
  gates. Clear the carry before changing its source. Initialize the other
  addend to zero and apply T to the first input so that a uniform superposition
  over all outputs cannot conceal an incorrect permutation.
- `unqomp-mutated-control`: append the inverse after the source changes; the
  residual garbage is exactly the carry input. This demonstrates the dependency
  problem addressed by Unqomp. The positive fixture uses exact CCX gates rather
  than reproducing Unqomp's relative-phase gate optimization.
- `dependency-order` and `dependency-order-broken`: a two-temporary AND chain
  with an output copy, testing reverse versus forward cleanup order.
- `reset-is-not-uncomputation`: reset cleans a Bell-state ancilla but leaves
  mixed data. The combined pure-state assertion must fail.
- `relative-phase`: an unwanted Z on the temporary leaves an observable phase
  on data even after the temporary returns to zero. Check the correct phased
  state as well as rejection of the incorrect identity specification.
- `borrowed-entangled-ancilla`: a dirty-ancilla echo computes AND into a clean
  output, preserving a Bell pair between the borrowed wire and its reference.
  This is an independently devised example; the borrowed wire must be restored
  to its original state rather than zero.
- `measurement-uncompute`: erase an AND using X-basis measurement and a
  classically controlled CZ. The omitted-correction assertion fails, while
  the corrected state passes. Adapted from Craig Gidney's [Halving the cost of
  quantum addition](https://quantum-journal.org/papers/q-2018-06-18-74/) and
  [Verifying Measurement Based Uncomputation](https://algassert.com/post/1903).
  Computation uses exact CCX; this tests the erasure identity rather than the
  paper's four-T implementation of AND.

## What the runner checks

Every fixture is parsed, translated, and typechecked before execution. The
runner executes its ordinary statements through `SymExec.simStmt` and calls
`SymExec.checkAssertion` at each annotated barrier, comparing the returned Bool
with the corresponding expectation. Assertions are observations; rejected
assertions do not constrain subsequent execution. A count mismatch, malformed
expectation, unsupported annotation placement, frontend error, exception, or
ten-second per-fixture timeout fails the suite. Prefix selection with no matches
also fails. The runner forces the typed AST, all verdicts, and final environment
inside the exception/timeout boundary.

Ordinary `SymExec` program declarations allocate physical zero states, using
the same code in this runner and in `simqasm`. All fixtures also explicitly
reset their qubits before use. Symbolic procedure inputs and specification
variables still use independent ket/bra matrix entries `|q><q'|`. Measurements
remain symbolic, so the feedforward test checks both outcomes without sampling.
The runner does not substitute inputs, repair heap headers, or rewrite states.
The mathematical oracles are the states written in the fixtures and their
hand-derived circuit identities; no independent quantum SDK was run.

These are finite state examples, not proofs for arbitrary input amplitudes,
arbitrary widths, or an automatic uncomputation algorithm. The Bell reference
test specifically exercises preservation of correlations. State comparison uses
the checker's existing equivalence up to a common normalization factor.

Use this Cabal suite to validate the assertions automatically. `simqasm` prints
individual assertion verdicts, but its exit code does not indicate assertion
failure. `tcqasm`'s separate `Simulation` backend ignores such annotations except
on loops. For a standalone run, use `cabal run simqasm -- PATH.qasm` and compare
each printed verdict with its `expect-assert` comment. Ten assertions are
deliberately false; their printed failures are expected.

The original runner substituted zero into fresh symbolic allocations and hid
a standalone-execution problem. Resetting an allocation `|q><q'|` leaves the
factor `[q=q']`; comparison with a normalized assertion then fails even for
correct circuits. Ordinary declarations now allocate a physical state directly,
while symbolic verification inputs retain their previous construction. The
runner's substitution workaround has been removed.

## Validation on this checkout

- `scripts/limited-run.sh cabal +RTS -N1 -RTS build -j1`: passed for all targets.
- The resource-limited `assertion-regression` command above: all 24 verdicts
  matched across all 11 fixtures.
- `python3 tests/assertions/standalone.py`: all 24 printed verdicts matched
  across the same 11 fixtures, each executed independently through `simqasm`.
  This check also catches discrepancies between the runner and standalone
  execution. Each invocation has a 60-second timeout, including any rebuild.
- `scripts/limited-run.sh env -u GHCRTS cabal +RTS -N1 -RTS run -j1 simqasm -- ccx.qasm`:
  the existing Toffoli contract still verifies with symbolic inputs.
- `scripts/limited-run.sh env -u GHCRTS cabal +RTS -N1 -RTS run -j1 tcqasm -- tests/assertions/programs/silq-phase-oracle.qasm`:
  parsed, typechecked, and simulated with no diagnostic. This is only a frontend
  smoke check, not validation of inline assertion verdicts. `GHCRTS` is unset
  because this existing executable does not enable runtime heap-limit options;
  the wrapper's virtual-memory, CPU, and wall-clock limits still apply.
- Both `cabal test openqasm3-conformance --test-options='--strict --supported' --test-show-details=direct`
  and `cabal test openqasm3-conformance --test-show-details=direct` were blocked:
  this checkout has no such test target. The repository guidance's
  `tests/openqasm3/README.md` and `REPAIRS.md` are also absent.
