OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit q; reset q; id q; bit result = measure q;
