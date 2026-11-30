OPENQASM 3.0;
// Expect successful symbolic execution.
include "stdgates.inc"; qubit q; reset q; h q; bit b = measure q; float result = float(int(bool(b)));
