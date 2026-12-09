OPENQASM 3.0;
// A coherent copy is entangled until the second CNOT removes the temporary.
qubit data;
qubit tmp;
reset data;
reset tmp;
h data;
cx data, tmp;
// expect-assert true computed-copy
@assert (data,tmp) ~> sum{a:bit}.|a,a>
barrier;
// expect-assert false entangled-temporary-is-not-clean
@assert tmp ~> |0>
barrier;
cx data, tmp;
// expect-assert true clean-and-coherent
@assert data ~> sum{a:bit}.|a>, tmp ~> |0>
barrier;
