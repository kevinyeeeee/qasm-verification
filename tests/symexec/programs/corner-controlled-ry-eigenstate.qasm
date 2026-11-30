OPENQASM 3.0;
// expect result bool false
// exact-density-oracle
// heap-consistent
include "stdgates.inc"; qubit[2] q; reset q; h q[0]; h q[1]; s q[1]; ctrl @ ry(pi) q[0],q[1]; s q[0]; h q[0]; bit result = measure q[0];
