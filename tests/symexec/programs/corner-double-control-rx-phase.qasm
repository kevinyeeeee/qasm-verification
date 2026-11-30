OPENQASM 3.0;
// expect result bool true
// exact-density-oracle
// heap-consistent
include "stdgates.inc"; qubit[3] q; reset q; h q[0]; x q[1]; ctrl(2) @ rx(2*pi) q[0],q[1],q[2]; h q[0]; bit result = measure q[0];
