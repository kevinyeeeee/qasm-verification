OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; gate flip a { x a; } qubit[2] q; reset q; x q[0]; ctrl @ flip q[0],q[1]; bit result = measure q[1];
