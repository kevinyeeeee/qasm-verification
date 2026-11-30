OPENQASM 3.0;
// expect result bool false
gate nothing a {} qubit q; reset q; nothing q; bit result = measure q;
