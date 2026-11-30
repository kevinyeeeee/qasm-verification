OPENQASM 3.0;
// expect result bool true
// exact-density-oracle
// heap-consistent
include "stdgates.inc"; qubit[2] q; reset q; h q[0]; ctrl @ rx(2*pi) q[0],q[1]; h q[0]; bit result = measure q[0];
