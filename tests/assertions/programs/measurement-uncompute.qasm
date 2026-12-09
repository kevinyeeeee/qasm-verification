OPENQASM 3.0;
// Measurement-based logical-AND erasure, following Gidney (2018/2019).
// https://quantum-journal.org/papers/q-2018-06-18-74/
// https://algassert.com/post/1903
// Use exact CCX to compute AND; this tests erasure, not the four-T compute.
qubit[2] data;
qubit tmp;
bit outcome = 0;
reset data;
reset tmp;
h data[0];
h data[1];
ccx data[0], data[1], tmp;
h tmp;
outcome = measure tmp;
reset tmp;
// X-basis measurement leaves phase (-1)^(outcome*a*b).
// expect-assert true measurement-cleans-temporary
@assert tmp ~> |0>
barrier;
// expect-assert false missing-feedforward-loses-coherence
@assert data ~> sum{a:bit,b:bit}.|a,b>, tmp ~> |0>
barrier;
if (outcome == 1) { cz data[0], data[1]; }
// expect-assert true feedforward-restores-coherence
@assert data ~> sum{a:bit,b:bit}.|a,b>, tmp ~> |0>
barrier;
