# SymExec audit

Audited the working-tree implementation of
`src/Feynman/Frontend/OpenQASM3/SymExec.hs`, including its interactions with
`TypeCheck.hs`, `Core.hs`, `SArith2.hs`, and balanced path sums. This audit adds
fixtures and a runner; it does not repair the executor or typechecker.
Source references below are relative to the repository root and refer to the
implementation as inspected. Existing experiments and source edits were preserved.

## Final P1 retest (2026-11-16; current)

**All covered P1 issues now pass. No remaining P1 defect is reproduced by this
suite.** Findings 10 and 11's final regressions pass: signed-to-bit-register
conversion preserves the bit pattern, popcount/equality observe the right value,
and a guarded high-index write into a concrete zero register succeeds. The
previous assignment, signed integer-cast, rotation-phase, heap/frame, scope,
comparison, and mixed-width regression cases continue to pass.

Full inventory: **176 programs — 134 PASS, 6 WRONG, 19 CRASH, 17 FRONTEND,
0 TIMEOUT**. This improves the preceding run by three wrong results and one
crash, with no new failures. `CURRENT-RESULTS.txt` records the latest per-program
results; older findings, counts, and `RESULTS.txt` remain as history. Finding 6
retains its **stop-gap** designation: its current tests pass, but this is not an
exhaustive proof of symbolic arithmetic or all possible input programs.

### P1

None remaining in the tested corpus. The strict targeted run of
`signed-to-bit-register`, `corner-cast-negative-bit-pattern`,
`cast-negative-bit-register-use`, and `bit-guarded-concrete-high-index` passes
**4/4**. Finding IDs 1–2 and 4–14 remain in the historical audit; findings 10/11
are now marked done for the covered cases. Finding 3 remains P2 by request.

### P2: remaining execution issues

- **Finding 3 — returns/early exit:** four wrong results from discarded returns,
  missing result conversion, and execution continuing after return.
- **Finding 15 — control-flow/statement coverage:** break, continue, end, while,
  indexed reset, and declarations under symbolic predicates still fail execution.
- **Finding 16 — gate/alias/library coverage:** five custom-gate execution cases
  reach `Unimplemented`, aliases reach `TODO`, and standard `p` has no runtime
  binding. Other absent primitive summaries and extern execution remain recorded
  as static limitations rather than newly exercised paths.
- **Finding 17 — powers:** zero, negative, and fractional powers crash; positive
  integral repetition passes.
- **Finding 18 — angles:** addition lacks modulo-2*pi wraparound, and angle-to-bit
  conversion crashes. Angle/uint scaling remains frontend-blocked.
- **Finding 19 — floats:** float32 precision is ignored; conversion of a genuinely
  symbolic measurement-derived value to float still crashes.
- **Findings 20/21 — latent/static risks:** complex post-operation cast support,
  symbolic rotation count/width handling, incomplete low-level shift/rotate cases,
  and unbounded arithmetic growth remain unproven. These are not new reproduced
  P1 failures; affected source paths are partly frontend-blocked.

The 6 wrong execution results are the four return fixtures, `angle-add-wrap`, and
`float32-precision`. The 19 execution crashes are aliases; break/continue/end/while;
five custom-gate calls; missing `p`; zero/negative/fractional powers; indexed reset;
angle-to-bit conversion; symbolic-to-float conversion; and two symbolic-declaration
fixtures. Counts are per program, not independent root causes.

### Frontend blockers: 17 fixtures

- Angle scaling by uint (1).
- Bit-register slicing and concatenation (3).
- Complex arithmetic and explicit complex casts (2).
- Standard math functions (2).
- Logical `!`, `&&`, `||` (3).
- Bit rotations `rotl`/`rotr` (3).
- Parameterized gate definitions (1).
- Built-in `U` and standard `id` (2; frontend exceptions rather than diagnostics).

The exact filenames are retained in `CURRENT-RESULTS.txt` and the preceding
retest's detailed blocker list. Executor failures such as `phase-p` are not
counted as frontend blockers.

### Validation for this run

- `cabal build`: passed.
- Full inventory: all 176 programs completed, with the counts above and no timeouts.
- Strict last-P1-reproducer run: 4/4 passed.
- Strict full `cabal test symexec-audit --test-show-details=direct`: fails on the
  recorded P2/frontend issues; no expectations were weakened and no tests skipped.
- `cabal run tcqasm -- tests/symexec/programs/cast-negative-bit-register-use.qasm`:
  exits successfully and prints the checked program. This command does not
  evaluate this suite's expectation comments, so it is not an independent oracle.
- Both `openqasm3-conformance` invocations remain unavailable: no such target or
  referenced corpus exists in this checkout. No baseline was changed.

## Retest before final P1 fixes (2026-11-16; historical)

The fixes for whole-variable assignment merging, concrete signed integer casts,
controlled full-turn rotation phases, and constant scope all pass their existing
reproducers and the covered follow-up cases. Finding 6 remains a **stop-gap**:
all its current fixtures pass, but the suite does not prove general symbolic
arithmetic correctness. Historical findings, IDs, and earlier test counts remain
below. Their old descriptions do not imply that a repaired reproducer still fails.

The existing 174 fixtures report **130 PASS, 8 WRONG, 19 CRASH, 17 FRONTEND,
0 TIMEOUT**. Two follow-up fixtures confirm observable defects and extend
coverage to **176 programs**: **130 PASS, 9 WRONG, 20 CRASH, 17 FRONTEND,
0 TIMEOUT**. `CURRENT-RESULTS.txt` contains the complete latest inventory;
`RESULTS.txt` remains the initial audit record. No failures are skipped or accepted
as a correctness baseline. Counts are per program, not per root cause.

### P1: remaining reproduced defects

- **Finding 10 — signed integer to bit-register conversion.** Concrete negative
  values are left negative when cast to `bit[n]`. `signed-to-bit-register` gets
  -1 rather than the eight-bit pattern 255; `corner-cast-negative-bit-pattern`
  gets -128 rather than 128. This is observable beyond the store representation:
  the new `cast-negative-bit-register-use` casts int[8] -1 to bit[8], then gets
  `popcount == -1` instead of 8 and false equality with `"11111111"`.
  Current `TCReg` casts apply `id` to concrete values, while integer target casts
  now normalize correctly. The remaining conversion needs unsigned normalization
  to the destination register width.

- **Finding 11 — guarded indexed write to a concrete register can crash.**
  The new `bit-guarded-concrete-high-index` initializes a valid concrete bit[8]
  zero and conditionally writes bit 7 under an input Boolean predicate. It crashes
  with `Prelude.head: empty list`. The symbolic slice-update path chooses
  `max n (maximum indices)` as its buffer length, but zero-based index 7 needs
  at least 8 entries. The minimal representation of concrete zero exposes the
  off-by-one. Previously covered whole-variable merges and writes into already
  full-width symbolic registers pass; this is a separate remaining slice case.

### P2: remaining execution limitations and narrower mismatches

- **Finding 3 — returns and early exit:** four return fixtures fail; blocks
  discard returned values and statements after `return` still execute. Keep
  this in P2 as requested, including return propagation through loops/calls and
  conversion to the declared return type.
- **Finding 15 — statement/control-flow coverage:** break, continue, end, while,
  indexed reset, and declarations under symbolic predicates still crash or report
  unsupported execution. Both symbolic declaration fixtures remain failures.
- **Finding 16 — declarations/aliases/library execution:** five gate-call fixtures
  reach `Unimplemented`; aliases reach `TODO`. Standard `p` is accepted by the
  checker but has no executor binding (`phase-p`). Other advertised primitive
  summaries remain absent by inspection; extern execution is still unimplemented
  and has no linked test implementation.
- **Finding 17 — gate powers:** zero, negative, and fractional powers crash on
  negative list indices; the positive integral case passes.
- **Finding 18 — angle semantics:** addition does not wrap modulo 2*pi;
  angle-to-bit conversion crashes. Angle/uint scaling is blocked by the frontend.
- **Finding 19 — floats:** float32 arithmetic uses double precision, and a
  measurement-dependent conversion to float raises the symbolic-to-concrete
  conversion error.
- **Findings 20/21 — latent, not newly reproduced through the frontend:** complex
  post-operation casts lack runtime support; symbolic rotation helpers have
  width/count issues; low-level shift/rotate instances contain incomplete cases;
  arithmetic size growth remains unbounded. Complex/math/rotation frontend
  blockers prevent treating those paths as tested successes. These static risks
  remain recorded separately from the observed failures above.

### Frontend blockers: 17 valid-language fixtures

- **Angle scaling by uint:** `angle-scale` (1).
- **Bit-register slicing/concatenation:** `bit-slice-read`, `bit-slice-write`,
  `bit-concatenation` (3).
- **Complex arithmetic/casts:** `complex-arithmetic`, `complex-identity-cast` (2).
- **Standard math functions:** `float-math`, `trigonometry` (2).
- **Logical operators:** `logical-not`, `logical-and`, `logical-or` (3).
- **Rotations of bit representations:** `rotate-concrete`, `rotate-right`,
  `rotate-width` (3).
- **Parameterized gate definitions:** `gate-parameter` (1).
- **Built-in U and standard id:** `builtin-u`, `identity-standard` (2). These
  crash inside gate-call typechecking rather than issuing ordinary rejections.

Scalar bit comparison and `!=` are no longer frontend/runtime failures in the
covered cases. The `phase-p` failure is an executor limitation, not a frontend
blocker: the program gets through typechecking.

### Validation for the latest retest

- `cabal build`: passed.
- `cabal test symexec-audit --test-options=--inventory --test-show-details=direct`:
  all 176 fixtures completed, with the counts above; no timeouts.
- `cabal test symexec-audit --test-show-details=direct`: fails on the remaining
  issues, as intended. Inventory mode's zero exit is not a strict-suite pass.
- `cabal run tcqasm -- tests/symexec/programs/cast-negative-bit-register-use.qasm`:
  exits successfully and prints the checked program; it does not run this suite's
  expectation comments or print observed count/equality values, so this is not
  independent validation of those semantic results.
- Both `openqasm3-conformance` invocations (strict supported and complete) remain
  unavailable because this checkout has no such target/corpus. Its baseline
  was not changed.

## First P1 batch retest (2026-11-16; historical)

The first P1 repair batch is recorded as completed by the user. Finding **3**
(return propagation and early exit) has been moved into **P2** at the user's
request. Finding **15** retains break/continue/end, while, and statement-coverage
limitations in P2. Stable finding IDs and original descriptions are preserved;
headings avoid Markdown auto-renumbering after the move. Solved original
reproducers remain as regression tests. Older counts, diagnoses, and source-line
references below are historical, not statements that every original defect persists.

The existing 136-program suite now reports **90 PASS, 10 WRONG, 19 CRASH,
17 FRONTEND, 0 TIMEOUT**. Added **38** specification-valid `corner-*` programs:
**25 PASS, 10 WRONG, 3 CRASH, 0 FRONTEND, 0 TIMEOUT**. The complete **174-program**
run reports **115 PASS, 20 WRONG, 22 CRASH, 17 FRONTEND, 0 TIMEOUT**.
`CURRENT-RESULTS.txt` records each result. `RESULTS.txt` preserves the initial audit.
These are observation counts, not counts of independent root causes.

### Remaining P1 corner cases

- **DONE: Findings 2/11: representation changes during assignment still lose widths.**
  `corner-assign-symbolic-to-concrete-wide` assigns symbolic uint[8] 128 to a
  concrete uint[8] zero and stores only its low bit (zero).
  `corner-assign-concrete-to-symbolic-wide` and
  `corner-bit-whole-concrete-to-symbolic` crash on a short RHS bit list.
  `corner-branch-high-bit` loses the high bit of a guarded assignment;
  `corner-branch-clear-high-bit` crashes. These are legal full-width assignments,
  not out-of-bounds source indices. Current `assignL` derives its update width
  from `symbolicBits old`, and concrete `toSymbolic` values have minimal width;
  RHS concrete zero/one can likewise be shorter than the update list.
  Retain the declared lvalue width, extend both old and new operands appropriately,
  and merge every bit at that width. Endpoint scalar writes and symbolic bool
  assignment pass; the gap concerns whole-value and conditional updates.

- **DONE: Findings 4/10: concrete signed values lose their sign.**
  `corner-signed-minimum-concrete` stores -128 in int[8], widens to int[16], and
  gets +128; `corner-cast-roundtrip-concrete` likewise interprets uint[8] 128
  cast to int[8] as +128. Their bitstring-backed counterparts pass. Current
  `TInt` casts mask concrete values without reinterpreting the high bit as a sign.
  Existing signed comparison/division/remainder and signed/unsigned round-trip
  fixtures also fail. All new signed expectations are representable: this is
  not an overflow-policy test. Unsigned modular wraparound tests pass.

- **DONE: Finding 9: controlled full-turn phases remain wrong.**
  Original ry-sign, CY-relative-sign, and CRz-relative-phase reproducers now pass.
  New positive/negative quarter-turn X/Y and controlled pi eigenstate checks
  also pass. However, `corner-controlled-r{x,y,z}-full-turn` and
  `corner-double-control-rx-phase` fail exact density oracles. An Rj(2*pi) is -I;
  controlling it applies a Z phase to a superposed control, so the final H must
  yield one. The Rz case yields zero. `evalAngle` reduces the angle into DMod2
  before `zexpgate` computes its half-angle global phase: 2*pi and zero become
  indistinguishable before halving. Keep sufficient angle information until the
  specified unitary phase has been computed. The tests assert density-header
  consistency as well; failures are not inferred solely from unresolved symbols.

- **DONE: Finding 13: constants still escape scopes.** `corner-scope-constant-block`
  replaces a global constant with a block-local constant.
  `corner-scope-nested-call-constant` calls a globally declared inner procedure
  from another globally declared procedure, then declares a local constant;
  that also overwrites the global. Current `closeProcScope` unconditionally sets
  the single `decScope` flag false, even when returning to a procedure. Save and
  restore that state per frame, and give block constants lexical lifetime too.
  Repeated calls and parameter copying pass. These tests use nested *calls*,
  not nested procedure declarations or any closure extension to OpenQASM.

### Corners that passed and limits of the follow-up

Finding 6 remains recorded as a **stop-gap**, not an exhaustive proof of arithmetic.
Its eight prior mixed-width fixtures and six additional widening/borrow,
zero-subtraction, multiplication-wrap, large-divisor quotient/remainder, and
signed-extension cases pass. The original measurement-based subtraction
reproducer passes too. Symbolic Boolean conversion, endpoint bit writes,
indexed conditional writes, dead guarded assignments, inactive-frame measurement
rewriting, signed bitstring casts, and nested-call parameter isolation pass the
selected observations. All 38 new programs pass this frontend's typechecker;
expectations avoid undefined inputs, invalid indices, and signed overflow.
The exact quantum oracle now **rejects** a malformed heap header instead of
repairing it, so finding 1's fix is required by those cases as well.

### Validation for this retest

- `cabal build`: passed.
- `cabal test symexec-audit --test-options=--inventory --test-show-details=direct`:
  completed all 174 fixtures with the counts above. Inventory mode returns zero
  deliberately and does not treat failures as accepted baselines.
- `cabal test symexec-audit --test-show-details=direct`: fails, as expected from
  the residual P1 defects and unresolved P2/frontend cases. No failures were skipped.
- `cabal run tcqasm -- tests/symexec/programs/corner-mixed-borrow-after-widening.qasm`:
  parses/checks the fixture, then the separate concrete simulator raises an error
  at `Simulation.hs:1265`. The symbolic executor passes this fixture.
- Both `openqasm3-conformance` invocations remain unavailable: this checkout has
  no such test target or referenced corpus. No conformance baseline was changed.

## Follow-up status (2026-11-15; historical)

The user reports items **1–2 and 4–7 handled**. Their original findings and
numbering remain below as historical descriptions, not claims that those exact
reproducers still fail. Existing user-added statuses on other findings are
preserved. **The fix for item 6 is a stop-gap:** related mixed-width and mixed
concrete/symbolic arithmetic may still be incorrect, and a broader change to
operand-width normalization and representation promotion may be needed.
Eight `mixed-arithmetic-*` fixtures now exercise both operand orders, symbolic
versus concrete width combinations, unsigned borrow/wraparound, a chained borrow,
addition/multiplication, and signed extension. No signed-overflow oracle is used.
The eight added cases and the original subtraction reproducer pass against the
current working tree. The three remaining item-9 reproducers still fail, while
CH involution passes. The initial 128-program totals and `RESULTS.txt` below
remain historical. The updated 136-program inventory reports **87 PASS,
13 WRONG, 19 CRASH, 17 FRONTEND, 0 TIMEOUT**. The strict targeted run of the
eight new fixtures plus the original item-6 reproducer passes all nine.

## Initial results and ranking (historical)

128 well-typed OpenQASM 3.0 programs: **58 PASS, 23 WRONG, 29 CRASH,
18 FRONTEND, 0 TIMEOUT**. Counts are per program; several fixtures share one
root cause. `RESULTS.txt` contains actual results for every fixture. There are
also 490 individual boundary-comparison assertions inside two of the programs.

P1 means a major wrong result or unexpected runtime exception in ordinary
execution. P2 means a narrower mismatch, explicit unsupported capability, or
latent defect blocked by an earlier frontend limitation. P3 covers minor
convention differences. There is no evidence of a P0 issue. Ranking reflects
impact on this experimental executor, rather than security impact.

## P1: original findings and remaining corner cases

### Finding 1: DONE: Measurement simplification corrupts the heap dimension.
   `SymExec.hs:270-290`: `compress` saves the original quantum output count in
   `trim`; `decompress` retains `take trim outVals` but sets `outDeg` to
   `outDeg ps - trim`, the number of appended classical outputs. It must restore
   the quantum output count instead. A first measurement can print the correct
   bit while leaving a heap with output count zero and two output polynomials.
   A second measurement, subsequent gates, and register measurements then crash
   with “Can't apply operator on a smaller space”. Reproduced by `heap-invariant`,
   `repeated-measurement`, `broadcast`, `bell-feedforward`, and
   `symbolic-branch-gates`. Repair this before assessing general adaptive circuits.

### Finding 2: DONE (covered whole-variable merging; remaining slice case is finding 11): Classical assignments in symbolic branches ignore the predicate.
   `SymExec.hs:923-928, 957-966, 449-466`: both branches run against the same
   store, and `assignL` overwrites values unconditionally. The else branch wins
   regardless of the measured condition. `symbolic-if-assignment` checks that a
   stored branch result equals its controlling bit and fails. Correct execution
   needs guarded merging of each modified classical value, with branch-local
   scope and return state handled separately. Passing `p` only to quantum
   operations does not implement classical symbolic execution.

### Finding 4: DONE: Concrete unsigned values lose their declared width.
   `SymExec.hs:585-609, 716-724`: integral casts apply `id` to concrete values;
   only symbolic values receive `setWidth`. Concrete arithmetic therefore escapes
   the declared range: `uint[8](255)+uint[8](1)` stores 256; `0-1` and unary
   negation store -1; complement of 15 stores -16. Left shift retains discarded
   high bits. `unsigned-wrap`, `unsigned-underflow`, `unsigned-negation`,
   `unsigned-complement`, and `left-shift-concrete` reproduce these failures.
   Bitstring-backed versions can pass, proving representation-dependent semantics.
   Use declared type/width information consistently rather than relying on an
   unbounded `Integer` constructor. Do not infer a required signed-overflow policy
   from these unsigned tests.

### Finding 5: DONE: A symbolic true converts to signed -1 instead of 1.
   `SymExec.hs:586`: constructing a signed `SBits [b]` makes `b` its sign bit;
   widening sign-extends it. `bool-to-signed-symbolic` produces eight ones while
   `bool-to-signed` produces concrete 1. The source bool is known true, so this is
   neither an overflow nor a limitation requiring a concrete value. Construct a
   nonnegative signed representation before widening.

### Finding 6: HANDLED — STOP-GAP (may require a larger change): Unsigned symbolic subtraction is not ordinary modular subtraction.
   `SymExec.hs:144-150, 838-840`, `SArith2.hs`'s `sNeg` and `sPlus`: the default
   `Num` subtraction adds a width-local negation. A concrete operand promoted to
   a minimal-width unsigned bit vector is negated at that small width before
   being widened. The lost borrow information cannot be recovered by a later
   result cast. `symbolic-unsigned-subtract` checks `(a-1)+1 == a` for a
   measurement-derived `uint[8]` and gets constant false. Fix operand widths and
   signedness before performing the operation, including mixed concrete/symbolic
   arithmetic. Ordinary quotient/remainder examples and signed minimum-value
   cases pass, but that does not establish general division correctness.

### Finding 7: DONE: Concrete right shift shifts left.
   `SymExec.hs:797-798` uses positive `shift`, just like left shift. In
   `right-shift-concrete`, 128 >> 2 produces 512 instead of 32. The bitstring
   version correctly produces 32, isolating the concrete implementation.

### Finding 8: DONE: Control modifiers are applied to density rails as if they were qubits.
   `SymExec.hs:555-557, 650-660, 968-975`: gate generation first calls
   `toDualRail`; `ctrl` then adds one wire, whereas each control qubit needs
   two rails. `ctrl @ x` and `negctrl @ x` crash with an input-degree mismatch.
   Apply unitary gate modifiers before forming the dual-rail channel. Phase
   conventions must also be preserved when adding controls.

### Finding 9: DONE (original and controlled full-turn reproducers pass): Several gate summaries have observable semantic errors.
   `SymExec.hs:502, 514-516`, `Balanced.hs:455-457, 517-524`:
   - `ry(pi/2); h` maps reset zero to measured one rather than zero. The S/H
     decomposition implements the opposite rotation sign.
   - Controlled Y has the wrong relative sign: `controlled-y-relative-phase`
     returns one in a circuit that should return zero. The surrounding S/Sdg
     conjugations are reversed; a controlled global sign is observable.
   - The `rzgate` primitive is a phase gate, omitting Rz's global phase. This is
     harmless for an isolated Rz density channel, but controlling that primitive
     in the built-in `crz` loses the required relative control phase.
     `controlled-rz-relative-phase` becomes nondeterministic instead of zero.
   - CH initially appeared to fail because simplification left a constrained
     symbolic result. Exact path summation verifies both the CH operator and
     the final density observation. It is not a demonstrated gate error.
   Separate CX, CY, CZ, and SWAP involution cases pass; CY's involution test alone
   would miss its controlled sign error.

   More precisely, these are valid unitary maps, but differ from the named
   OpenQASM operations. With the conventional Pauli matrices and
   `Rj(theta) = exp(-i theta sigma_j / 2)`, the summaries at the initial audit implemented:

   - `ry(theta) = exp(i theta/2) Ry(-theta)`. Reversing the rotation sign is a
     possible alternative convention, but does not match OpenQASM's fixed
     convention or the Pauli Y already supplied by the toolkit. For theta=pi/2,
     reset zero becomes |-> rather than |+>; a following H measures one rather
     than zero. The extra global factor is harmless only while uncontrolled.
   - `cy = C(-Y) = (Z on control) C(Y)`. Standalone -Y and Y have the same
     density channel, but controlling that minus sign introduces a relative
     phase. The off-control block remains I, so this is not a global phase of
     the two-qubit operator. It also disagrees with `ctrl @ y`, whose primitive
     Y has the standard sign. Thus this is an internal consistency issue as
     well as an OpenQASM mismatch.
   - The primitive `rz(theta)` is `P(theta) = diag(1, exp(i theta))`, while
     OpenQASM specifies `Rz(theta) = exp(-i theta/2) P(theta)`. Their uncontrolled
     density channels agree exactly. However, `crz(theta)` is consequently
     `C(P(theta)) = (P(theta/2) on control) C(Rz(theta))`. This is a legitimate
     controlled-phase gate (OpenQASM `cp`), but not OpenQASM `crz`. A superposed
     control and target zero distinguish them: at theta=pi, a following S and H
     on the control yields deterministic zero for CRz, versus equal zero/one
     probabilities for CP. The same missing global-phase convention affects
     adding controls to the phase-style `rz` and to `rx`, whose initial summary
     was `exp(i theta/2) Rx(theta)`.

   Internal phase-style Rz conventions are reasonable and need not be changed
   throughout the algebra library. The OpenQASM adapter must restore the specified
   unitary phase before applying quantum controls. These findings do not mean
   the outputs cease to be physically meaningful quantum operations. CH is
   excluded from the semantic-error claims, as noted above.

### Finding 10: DONE (integer and bit-register conversion regressions pass): Legal same-width signed/unsigned conversions can crash.
    `SymExec.hs:593, 613-615` rejects negative concrete signed values when casting
    to unsigned, rather than preserving the bit pattern. The signed -> unsigned
    -> signed round trip crashes for concrete -1 but passes for bitstring-backed
    -1. `signed-unsigned-roundtrip` and its bitstring counterpart isolate this.
    A signed-to-bit-register cast also retains concrete -1 instead of the
    register's nonnegative bit pattern (`signed-to-bit-register`). These are
    ordinary same-width casts, not tests of unspecified narrowing behavior.

### Finding 11: DONE (whole-value and guarded indexed-write regressions pass): Scalar bit indexing has inconsistent runtime types, and writes crash.
    `SymExec.hs:298-318, 450-466`: reading a register bit yields `VUInt`, while
    scalar bit operations and conditions expect `VBool`. `bit-index-read` alone
    passes its numerical oracle, but using that result directly in an
    if-condition crashes (`bit-index-condition`); comparison with another explicitly
    typed bit is incorrectly frontend-rejected (`bit-index-comparison`).
    Writing `bits[1] = true` reaches a missing `assignL` pattern because it only
    accepts `VUInt`, not `VBool`, for slices. Fix the scalar-bit representation at
    both read and write boundaries.

### Finding 12: DONE: `!=` is typechecked but has no executor implementation.
    `SymExec.hs:806-830` implements equality and ordered comparisons but omits
    `NEqOp`; `inequality` crashes with “Bad operands to binary operator”. This is
    a common operation over otherwise supported values, not an exotic feature.

### Finding 13: DONE (covered block/nested-call cases pass): Lexical constants overwrite or hide unrelated bindings.
    `SymExec.hs:359-365, 880-884`: every const declaration goes into `globals`,
    and lookups search globals before local scopes. A local variable shadowing a
    global constant reads the constant (`constant-shadow`); a procedure-local
    constant overwrites a global constant permanently (`constant-procedure-scope`).
    Constants should follow lexical scope; global procedure definitions need a
    separate treatment from local const variables.

### Finding 14: DONE: Range evaluation unnecessarily narrows integers to host `Int`.
    `SymExec.hs:327-332, 708-714`: `resolveInt` converts arbitrary exact integers
    to machine integers. `large-range-index` uses a singleton range at 2^64 with
    an `int[128]` induction variable; the loop runs at the wrapped value zero.
    `large-integer-exact` and `unsigned-wide-comparison` show that ordinary
    arithmetic handles the value correctly. Range arithmetic must remain exact;
    only checked, bounded list/heap indexing should use host `Int`.

## P2: unsupported features and narrower or latent defects

### Finding 3: OPEN (P2 by request): Subroutine returns are discarded, and execution continues after return.
   `SymExec.hs:911-916, 930-940, 726-738`: a block folds return values but always
   returns `Nothing`; even the fold continues executing all subsequent statements.
   For loops similarly discard results and do not terminate on return.
   `subroutine-return` expects 5 and receives `VUnit`; nested returns fail too.
   `subroutine-early-return` performs an `x` after `return`, changing a measured
   zero to one. Introduce explicit control-flow outcomes and propagate them
   through blocks, loops, and calls. A returned expression also needs conversion
   to the declared return type; calls currently ignore that type.

### Finding 15: OPEN (P2): Statement coverage and control-flow exits.

   Indexed reset is legal,
    but only `SReset (EVar ...)` is handled (`reset-index`). `break`, `continue`,
    and `end` are absent from `simStmt` and crash. `while` throws an explicit
    unsupported error. Symbolically controlled local declarations throw
    “invalid stmt in symbolic branch”, including a declaration with no escaping
    effects (`symbolic-local-only`). These limitations need deliberate handling
    or a capability diagnostic before execution. The unexpected indexed-reset
    crash is especially relevant to ordinary quantum programs.

### Finding 16: Gate declarations are stored but never executed.

   `DGate` creates a
    `VProc` with no summary, and `generateGateSummary` throws “Unimplemented”.
    Unused declarations pass; empty, nested, controlled, broadcast, and ordinary
    gate calls crash. Parameterized gate definitions are blocked even earlier by
    coercing an `angle` parameter to float in the frontend. This is the known
    missing feature requested for the suite, kept distinct from regressions in
    supported primitive gates. Aliases also throw `TODO`; externs have no linking
    or execution mechanism. An extern-dependent program cannot have an independent
    execution oracle without defining the external implementation.

### Finding 17: Gate powers accept only positive integral repetition in practice.
    `SymExec.hs:661-663`: pow(0) indexes at -1. Negative powers encounter an
    unnecessary unsigned conversion inserted by `TypeCheck.hs:874-876` before
    the executor could invert anything. Fractional powers are converted to uint;
    0.5 becomes zero and reaches the same negative-index crash. Positive pow(2)
    works. These need distinct zero, negative, and fractional cases rather than
    unconditionally indexing an iteration list.

### Finding 18: Angles are represented as unquantized, nonmodular doubles.
    `castValue` handles float -> angle by identity; angle arithmetic is ordinary
    floating arithmetic. `angle-add-wrap` returns 2pi instead of zero.
    Angle-to-bit conversion crashes (`angle-bit-cast`); angle bit operations and
    bool conversion have missing runtime patterns as well. Ordinary angle
    multiplication by uint is blocked by the frontend. Result casts do not
    implement angle precision, wraparound, or bit reinterpretation.

### Finding 19: Float precision and symbolic real values have limits.

   `VFloat Double`
    and `TFloat _` casts ignore declared width; `float32-precision` produces
    16777217 rather than the representable float32 result 16777216. A genuinely
    measurement-dependent int -> float conversion throws `castS`'s runtime error
    (`symbolic-float-conversion`). This latter case requires a richer symbolic
    real representation or an explicit backend limitation; it is not evidence
    that all classical conversions must become concrete. The symbolic bool ->
    int error above is independently avoidable.

### Finding 20: Unnecessary post-operation casts contain latent crashes.
    `evalExpr` unconditionally calls `castValue` after unary and classical binary
    operations. `castValue` has no complex target case at all, including identity,
    so an already-complex result from `evalBop`/`evalUop` would fail its post-cast.
    This was established by source inspection; current complex fixtures are
    stopped by frontend type/cast errors and do not reproduce that executor path.
    Quantum values are special-cased for binary expressions, but legal classical
    types still require total identity casts. More generally, conversions should
    use the resolved source and destination types rather than infer them solely
    from an underspecified `Value` constructor.

### Finding 21: Symbolic arithmetic contains hidden rotation and scalability risks.
    The `Bits (SBits ...)` instance in `SArith2.hs` repeats `True` in both branches
    of `shift` and `rotate`, leaving zero/negative counts unmatched. `sLRot` and
    `sRRot` do not reduce counts modulo width; for a three-bit value a four-bit
    rotation can incorrectly become identity. The public `rotl`/`rotr` fixtures
    are frontend-blocked, so these remain static findings rather than reproduced
    end-to-end results. `indicatorSum` builds an infinite list followed by
    `foldr (zipWith (+))` and is another latent termination hazard, currently
    unused by this executor. Symbolic shifts can allocate exponentially large
    bit lists; symbolic power repeatedly doubles width. No complexity budget is
    enforced. The suite's timeouts are a harness guard, not a complexity proof.

## Original frontend blockers and coverage limits (historical)

The 18 FRONTEND results are retained as valid-language regression programs:
angle/uint scaling; bit slicing, concatenation, and scalar bit comparison; complex expressions and casts;
standard math functions; logical `!`, `&&`, `||`; `rotl`/`rotr`; parameterized gates;
and builtin uppercase `U` and standard `id`. Some are rejections, while `U` and
`id` reach a partial pattern in gate-call checking. Consequently the audit does
not claim these executor paths were exercised through the current pipeline.
`NEqOp`, indexed reset, bit conditions, and bit writes get through checking and then crash.
Standard `p` is recognized by the checker but absent from the executor's gate
map (`phase-p`); other declared standard gates such as `sx`, `cp`, `crx`, `cry`,
`cu`, and `cswap` are also absent by inspection. Includes are ignored by SymExec,
so availability must be established by frontend expansion or primitive summaries.

Initialized concrete and bitstring-backed arithmetic, negative quotient and
remainder, signed minimum division/remainder, all five implemented comparisons
at boundary values, floating arithmetic, narrowing from float by truncation,
finite ranges/sets, local variable scope, parameter copy semantics, and several
primitive gate identities pass their selected observations. Input symbolic
self-equality passes. This is not exhaustive symbolic arithmetic verification.

The store/environment utilities were also inspected. `compress` includes active
and inactive frames but not globals: globals must remain concrete or otherwise
be incorporated into rewriting. Procedure-local const expressions currently
violate that intended distinction. `VList` contents are not recursively collected
by `isSymbolic`; lists are presently mainly ephemeral range values. Undefined
classical scalars deliberately become symbolic or `VUndefined`; no test treats
reading an uninitialized classical value as a specification error. Quantum
allocation uses symbolic initial ket/bra variables, consistent with leaving the
initial state unspecified; the tests explicitly reset before observing it.
Unchecked `!!`, `fromJust`, `head`, `tail`, and partial matches remain fragile
interfaces. This suite deliberately avoids invalid source programs that might
trigger them for legitimate runtime-error reasons. Dynamic symbolic indexing,
array values, physical-qubit allocation, arbitrary real symbolic functions,
extern implementations, and full distribution equivalence are outside the
suite's proven coverage. Arrays are absent from the core type model here.

Four fixtures use exact density summation after the fast symbolic observation
proved insufficient: CH involution, the combined two-qubit involutions, controlled
Rz relative phase, and symbolic if assignment. The oracle initializes residual
allocation free variables to zero (a valid initial density matrix for these fully
reset programs), appends the observed Boolean polynomial, sums path weights on
diagonal density outputs, and requires unit probability for the expected bit.
It reconstructs the output dimension only in its read-only evaluation view to
isolate semantic questions from the separately tested heap-header corruption.
CH and the combined involutions pass; controlled Rz and branch assignments fail
this exact test. No semantic error is inferred solely from a nonconstant path bit.

## Low-priority arithmetic conventions

`quot`/`rem` and `sQuot`/`sMod` implement truncation-style signed division in the
examples tested; the negative-remainder fixture expects -1 for -7 % 3 and passes.
Do not rank the name `sMod` or the rem/mod convention alongside the errors above.
The floating `ModFnOp` and `ModOp` use different formulas, but their ordinary
source calls are frontend-blocked and no claim of a major demonstrated error is
made here. Likewise, integer narrowing outside the representable range can have
implementation-specific behavior; this audit does not label every such choice a
semantic violation. Unsigned operations, same-width bit-preserving casts, and
avoidable conversions are the concrete issues identified above.

## Original validation and references (historical)

- `cabal build`: passed after adding the suite.
- `cabal build exe:simqasm exe:tcqasm`: passed (up to date before suite addition).
- `cabal test symexec-audit --test-options=--inventory --test-show-details=direct`:
  completed all programs; counts above. Inventory mode deliberately returns zero.
- `cabal test symexec-audit --test-show-details=direct`: fails on the recorded
  correctness defects, as intended; no expected-failure baseline masks them.
- `cabal run tcqasm -- tests/quantum.qasm`: the existing concrete simulator crashes
  in `Simulation.hs`'s statement dispatch; this is separate from SymExec.
- `cabal check`: reports existing `-O2` and missing base upper-bound packaging
  warnings; the added source-file field parses correctly.
- `cabal exec -- runghc -package=Feynman /tmp/check_ch.hs`: independent exact
  operator check confirmed CH squared is identity on the tested basis states and
  a superposed control; permanent density-oracle fixtures retain this check.
- Both requested `openqasm3-conformance` invocations (strict supported and full):
  unavailable because no such test target exists in this checkout. The referenced
  `tests/openqasm3/README.md` and `REPAIRS.md` are also absent. No conformance
  expectations or unsupported-array baseline were changed.

Semantic references: [OpenQASM 3.0 types and casting](https://openqasm.com/versions/3.0/language/types.html),
[classical instructions](https://openqasm.com/versions/3.0/language/classical.html),
[subroutines](https://openqasm.com/versions/3.0/language/subroutines.html),
[gate declarations and modifiers](https://openqasm.com/versions/3.0/language/gates.html),
and the [standard library, including version-introduction labels](https://openqasm.com/language/standard_library.html).
These distinguish unsigned wraparound, Boolean conversion, angle representations,
return flow, gate parameters, and controlled relative phases. Standard-type
precision-losing casts outside their target range are implementation-specific;
that allowance does not make the demonstrated width and representation
inconsistencies harmless.
