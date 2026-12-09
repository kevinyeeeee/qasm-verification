OPENQASM 3.0;
// t0=a*b; t1=t0*c. Clear dependencies last, after copying the result.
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
ccx tmp[0], data[2], tmp[1];
ccx data[0], data[1], tmp[0];
// expect-assert true reverse-dependency-order
@assert (data,result) ~> sum{a:bit,b:bit,c:bit}.|a,b,c,a*b*c>, tmp ~> |0,0>
barrier;
