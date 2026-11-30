OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit[2] q; reset q; h q[0]; cx q[0],q[1]; bit b = measure q[0]; if (b) { x q[1]; } bit result = measure q[1];
