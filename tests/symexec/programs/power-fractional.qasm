OPENQASM 3.0;
// expect result bool false
include "stdgates.inc";
qubit q; reset q; h q; pow(0.5) @ z q; inv @ s q; h q; bit result = measure q;
