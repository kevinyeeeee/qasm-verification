OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit q; reset q; pow(0) @ x q; bit result = measure q;
