OPENQASM 3.0;
// Silq's nonQfree counterexample, specialized to y=z=0.
// https://silq.ethz.ch/overview#impossible-uncomputation
// H creates a temporary, which controls a change to z. Applying H again
// cannot erase that temporary: its information has spread to z.
qubit tmp;
qubit target;
reset tmp;
reset target;
h tmp;
cx tmp, target;
h tmp;
// expect-assert true non-qfree-joint-state
@assert (tmp,target) ~> sum{a:bit,b:bit}.exp(a*b)|b,a>
barrier;
// expect-assert false inverse-h-does-not-clean-entangled-temporary
@assert tmp ~> |0>
barrier;
