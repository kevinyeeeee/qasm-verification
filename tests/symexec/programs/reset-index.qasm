OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit[2] q; reset q; x q[0]; reset q[0]; bit result = measure q[0];
