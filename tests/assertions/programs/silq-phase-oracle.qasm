OPENQASM 3.0;
// Silq Grover overview: compute f, phase, uncompute f; f(a,b)=a*b.
// https://silq.ethz.ch/overview#uncomputation
qubit[2] data;
qubit tmp;
reset data;
reset tmp;
h data[0];
h data[1];
ccx data[0], data[1], tmp;
z tmp;
// expect-assert false missing-uncomputation
@assert tmp ~> |0>
barrier;
ccx data[0], data[1], tmp;
// exp(p) in specifications means exp(i*pi*p).
// expect-assert true phase-oracle-with-clean-garbage
@assert data ~> sum{a:bit,b:bit}.exp(a*b)|a,b>, tmp ~> |0>
barrier;
// A clean ancilla alone cannot detect an accidentally removed phase.
// expect-assert false phase-must-survive-cleanup
@assert data ~> sum{a:bit,b:bit}.|a,b>, tmp ~> |0>
barrier;
