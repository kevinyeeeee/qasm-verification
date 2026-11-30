OPENQASM 3.0;
// expect result bool true
qubit q; reset q; U(pi,0,pi) q; bit result = measure q;
