OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit q; reset q; h q; p(pi) q; h q; bit result = measure q;
