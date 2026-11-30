OPENQASM 3.0;
// expect result bool true
include "stdgates.inc";
qubit[3] q; reset q; x q[0]; x q[1]; ccx q[0],q[1],q[2]; bit result = measure q[2];
