OPENQASM 3.0;
// expect result bool false
// exact-density-oracle
// heap-consistent
include "stdgates.inc"; qubit q; reset q; rx(-pi/2) q; sdg q; h q; bit result = measure q;
