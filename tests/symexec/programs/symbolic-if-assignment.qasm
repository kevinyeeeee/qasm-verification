OPENQASM 3.0;
// exact-density-oracle
// expect result bool true
include "stdgates.inc"; qubit q; reset q; h q; bit b = measure q; int value = 0; if (b) { value = 1; } else { value = 0; } bool result = bool(value) == bool(b);
