OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit q; reset q; box [10ns] { x q; } delay[5ns] q; barrier q; bit result = measure q;
