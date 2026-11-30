# QFT symbolic-execution diagnosis (2026-11-19)

The executor's output matches the circuit currently written in
`benchmarks/pldi/qft.qasm`. That circuit is not the ordinary QFT: it uses
controlled Rz where controlled phase is required. The ket-level postcondition
is the ordinary positive-exponent Fourier kernel, up to normalization. Its
conversion to a density path sum has a separate missing conjugation. The printed
`Equal?: True` is a false positive caused by a phase-insensitive comparator.
No implementation or benchmark source was changed for these experiments.

## 1. The circuit: CRz versus controlled phase

Using little-endian input/output integers and N = 2^n, the intended transform is

    F[r,q] = exp(2*pi*i*q*r/N) / sqrt(N).

The input swaps followed by increasing-index Hadamards and controlled phases
implement this ordering. The swap convention is not the cause of this mismatch.
But OpenQASM defines

    P(theta)   = diag(1, exp(i*theta))
    Rz(theta)  = exp(-i*theta/2) P(theta)
    CRz(theta) = (P(-theta/2) on control) CP(theta).

The extra phase is relative between the control-zero and control-one branches;
it is not an overall global phase. In this circuit each control has already
passed its Hadamard and is not subsequently changed. Thus the actual transform
is U = D F, with the output-diagonal phase

    D[r,r] = exp(-i*pi * sum_i r_i * (1/2 - 1/2^(n-i))),  i=0..n-2.

For n=4 this becomes

    D[r,r] = exp(-i*pi * (7*r_0/16 + 3*r_1/8 + r_2/4)).

These are the linear output-bit phase terms in the executor's path sum.
For input zero, the ideal QFT is the uniform positive-amplitude state, whereas
this circuit has those output-dependent phases. Both have uniform measurement
probabilities, so probabilities alone cannot distinguish them.

To implement the QFT postcondition, replace the line-12 gate with `cp` once its
primitive is implemented, or use the already supported exact construction:

```qasm
ctrl(2) @ gphase(2*pi/(2**(j-i+1))) a[i], a[j];
```

The diagnostic makes this replacement in memory only. Alternatively, retain CRz
and explicitly include D in the desired postcondition if that is the transform
intended by the benchmark.

## 2. The specification density operator lacks conjugation

`SymExec.hs`, `checkDecl`'s `evalCond`, computes:

```haskell
ps  <- specToPS expr
ps' <- primeGhosts ps
```

`primeGhosts` renames ghost variables but leaves the phase unchanged. Combining
these gives a product of ket amplitudes, not a ket amplitude times a conjugated
bra amplitude. A Fourier specification therefore produces phase

    exp(2*pi*i*(q*r + q'*s)/N)

instead of

    exp(2*pi*i*(q*r - q'*s)/N).

Apply conjugation when constructing the bra-side state, for both preconditions
and postconditions:

```haskell
ps' <- conjugate <$> primeGhosts ps
```

Leave `primeGhosts` as a renaming utility. Conjugation belongs to density-state
construction. The current basis-state precondition has no phase, which is why
this problem only becomes visible in the Fourier postcondition.

This is not a harmless scalar discrepancy: at q=q'=1 the raw specification
has complex diagonal entries and trace zero. A density operator for that input
must have real nonnegative diagonal entries and trace one.

## 3. Normalization is separate from the missing conjugation

`sumover` adds path variables without a normalization factor. The written ket
sum has norm sqrt(N), so the corresponding unnormalized outer product has trace
N. For n=4 the pure-state normalization is 1/4 and the density normalization is
1/16, matching the executor's `sde = 8`.

If assertions intentionally identify states up to normalization, an omitted
scalar can be acceptable, but it does not repair the missing bra conjugation or
the CRz/CP difference. If exact physical density operators are required, include
normalization explicitly. The diagnostic assigns the Fourier ket `sde = n`
before forming its conjugated tensor product. This is specific to this uniform
Fourier sum, not a general rule that every `sum` should be normalized that way.
The current spec evaluator has unimplemented square-root/division cases, so
adding an arbitrary scalar normalization expression may require evaluator work.

## 4. `uglyequiv` is not a phase-sensitive equivalence check

`Balanced.hs:1370-1399` drops overall scalar factors and then compares ratios of
squared amplitude magnitudes. It never compares relative complex phases.
The diagnostic confirms:

    uglyequiv (identity 1) zgate == (True,0).

Identity and Z are distinct even as quantum channels. Thus the printed True on
the benchmark cannot settle this question. There is an additional anchoring
problem: a first nonzero coefficient ratio of one leaves the reference ratio
unset, so later coefficients can establish a different ratio.

For equality up to one common complex scalar, take the first nonzero coefficient
pair (x0,y0), then require exact cross-products x*y0 == y*x0 for every pair,
with matching zero support. This avoids division and preserves relative phases.
For normalized density operators, require exact coefficient equality instead.
Do not repair the comparator by checking magnitude ratios more precisely; that
still discards the information this example needs.

## 5. The generic root-of-unity printer doubles exponents

`Balanced.hs:169` prints the generic order-j case using `makeIntegral j`, whereas
exp(i*pi*p) = zeta_j^((j/2)*p). The special cases for orders 2, 4, and 8 already
use the correct half-order factors. The diagnostic example is:

    rzgate(pi/8) prints zeta_16^(2*x), but should print zeta_16^x.

Use `makeIntegral (j div 2)` in that generic branch under the usual
zeta_j = exp(2*pi*i/j) convention. This affects presentation, not the internal
phase polynomial or the numeric evaluations used here.

## Reproduction and independent checks

Run from the repository root:

```sh
cabal run simqasm -- benchmarks/pldi/qft.qasm
cabal exec -- runghc -package=Feynman tests/symexec/QftDebug.hs
python3 tests/symexec/QftDebugCheck.py
```

The diagnostic evaluates the actual typechecked body directly without relying on
the annotation comparator. It evaluates both the CRz program and an in-memory
controlled-phase variant, and extracts both raw and conjugated/normalized spec
density operators. It writes exact cyclotomic coefficients converted to numeric
entries in `/tmp/qft-debug.csv`; the Python check independently constructs the
Fourier and D*Fourier density formulas using only `cmath`.

Coverage: all 16 input matrix units |q><q'| for n=2; representative matrix units
|0><0|, |1><1|, and |0><1| for n=3 and n=4. Every output density entry is checked
for those inputs (4,864 entries across the four variants). This includes input
coherence, not only basis-state output probabilities. It is not exhaustive
enumeration of the n=3/n=4 superoperators. The D formula follows directly from
the controlled-gate identities and applies generally to the displayed circuit.

Observed maximum numerical discrepancy from the independently derived formulas:
less than 3e-15. Controlled-phase execution and the corrected specification both
match the ordinary Fourier formula. CRz execution matches D*Fourier. The raw spec
matches the plus-sign bra formula, confirming the conjugation diagnosis.

For n=4, input |0><0|, the output density entry [0,1] is:

- CRz circuit: 0.01219314512600802 + 0.0612990800252019 i.
- Controlled-phase circuit: 0.0625.
- Raw spec: 1.
- Conjugated, normalized spec: 0.0625.

Raw-spec trace: 16 for input |0><0| and zero for |1><1|. Corrected-spec and both
executed circuits have trace one on those inputs.

Reference: [OpenQASM standard library](https://openqasm.com/language/standard_library.html),
which distinguishes controlled phase from controlled Rz and fixes the unitary
phase conventions used in this diagnosis.
