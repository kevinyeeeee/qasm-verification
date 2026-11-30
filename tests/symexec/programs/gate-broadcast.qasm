OPENQASM 3.0;
// expect result integer 3
include "stdgates.inc"; gate flip a { x a; } qubit[2] q; reset q; flip q; bit[2] result = measure q;
