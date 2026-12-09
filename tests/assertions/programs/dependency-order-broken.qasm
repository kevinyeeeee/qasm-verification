OPENQASM 3.0;
// Clearing t0 too early prevents t1's inverse from recovering its control.
qubit[3] data;
qubit[2] tmp;
qubit result;
reset data;
reset tmp;
reset result;
h data[0];
h data[1];
h data[2];
ccx data[0], data[1], tmp[0];
ccx tmp[0], data[2], tmp[1];
cx tmp[1], result;
ccx data[0], data[1], tmp[0];
ccx tmp[0], data[2], tmp[1];
// expect-assert false forward-order-leaves-garbage
@assert tmp ~> |0,0>
barrier;
// expect-assert true exact-residual-dependency
@assert (data,tmp,result) ~> sum{a:bit,b:bit,c:bit}.|a,b,c,0,a*b*c,a*b*c>
barrier;
