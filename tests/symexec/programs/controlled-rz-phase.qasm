OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit[2] q; reset q; x q[0]; h q[1]; crz(pi) q[0],q[1]; h q[1]; bit result = measure q[1];
