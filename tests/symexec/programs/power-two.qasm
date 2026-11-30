OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit q; reset q; pow(2) @ x q; bit result = measure q;
