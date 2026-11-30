OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; gate flip a { x a; } qubit q; reset q; flip q; bit result = measure q;
