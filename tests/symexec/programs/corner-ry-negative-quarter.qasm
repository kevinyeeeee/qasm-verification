OPENQASM 3.0;
// expect result bool true
// exact-density-oracle
// heap-consistent
include "stdgates.inc"; qubit q; reset q; ry(-pi/2) q; h q; bit result = measure q;
