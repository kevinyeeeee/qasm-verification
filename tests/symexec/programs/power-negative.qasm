OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit q; reset q; pow(-1) @ x q; bit result = measure q;
