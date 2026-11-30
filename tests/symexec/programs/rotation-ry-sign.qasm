OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit q; reset q; ry(pi/2) q; h q; bit result = measure q;
