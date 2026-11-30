OPENQASM 3.0;
// expect result integer 1
include "stdgates.inc"; qubit q; reset q; h q; bit b = measure q; int result = 0; if (b) { int local = 1; result = local; } else { result = 1; }
