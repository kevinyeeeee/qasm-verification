OPENQASM 3.0;
// Reset clears the physical ancilla but destroys the data's coherence.
qubit data;
qubit tmp;
reset data;
reset tmp;
h data;
cx data, tmp;
reset tmp;
// expect-assert true reset-cleans-ancilla
@assert tmp ~> |0>
barrier;
// expect-assert false reset-does-not-restore-coherence
@assert data ~> sum{a:bit}.|a>, tmp ~> |0>
barrier;
