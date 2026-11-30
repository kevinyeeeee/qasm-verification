OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; def f(qubit q) { x q; } qubit q; reset q; f(q); bit result = measure q;
