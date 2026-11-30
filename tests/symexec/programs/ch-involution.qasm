OPENQASM 3.0;
// exact-density-oracle
// expect result bool false
include "stdgates.inc";
qubit[2] q; reset q; h q[0]; ch q[0],q[1]; ch q[0],q[1]; h q[0]; bit result = measure q[0];
