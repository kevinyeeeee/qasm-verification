OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; def f(qubit q) { return; x q; } qubit q; reset q; f(q); bit result = measure q;
