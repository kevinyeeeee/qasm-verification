OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit q; reset q; h q; rz(pi/2) q; inv @ s q; h q; bit result = measure q;
