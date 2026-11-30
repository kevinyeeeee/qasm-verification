OPENQASM 3.0;
// expect result integer 1
include "stdgates.inc"; qubit q; reset q; h q; bit b = measure q; if (b) { int local = 1; } int result = 1;
