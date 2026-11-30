OPENQASM 3.0;
// expect result bool false
// exact-density-oracle
// heap-consistent
include "stdgates.inc"; def readbit(qubit q) { bit local = measure q; } qubit q; reset q; readbit(q); bit result = measure q;
