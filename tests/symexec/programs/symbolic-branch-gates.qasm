OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit[2] q; reset q; h q[0]; bit b = measure q[0]; if (b) { x q[1]; } bit c = measure q[1]; bool result = b == c;
