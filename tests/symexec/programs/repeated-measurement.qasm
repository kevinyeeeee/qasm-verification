OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit q; reset q; h q; bit a = measure q; bit b = measure q; bool result = a == b;
