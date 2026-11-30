OPENQASM 3.0;
// expect result bool false
include "stdgates.inc"; qubit q; reset q; gphase(pi/2); bit result = measure q;
