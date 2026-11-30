OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; gate turn(theta) a { rx(theta) a; } qubit q; reset q; turn(pi) q; bit result = measure q;
