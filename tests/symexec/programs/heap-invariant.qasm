OPENQASM 3.0;
// expect result bool false
// heap-consistent
qubit q; reset q; bit result = measure q;
