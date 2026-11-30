OPENQASM 3.0;
// expect result bool true
include "stdgates.inc";
qubit q; reset q; rx(pi) q; bit result = measure q;
