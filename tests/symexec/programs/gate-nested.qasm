OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; gate flip a { x a; } gate twice a { flip a; flip a; } qubit q; reset q; twice q; bit result = measure q;
