OPENQASM 3.0;
// A stray Z on a computed temporary leaves a relative phase after cleanup.
// All computational-basis probabilities and the clean-ancilla test agree.
qubit data;
qubit tmp;
reset data;
reset tmp;
h data;
cx data, tmp;
z tmp;
cx data, tmp;
// expect-assert true garbage-clean-despite-phase-error
@assert tmp ~> |0>
barrier;
// expect-assert false identity-spec-detects-phase-error
@assert data ~> sum{a:bit}.|a>, tmp ~> |0>
barrier;
// expect-assert true actual-relative-phase
@assert data ~> sum{a:bit}.exp(a)|a>, tmp ~> |0>
barrier;
