OPENQASM 3.0;
// expect result integer 3
include "stdgates.inc"; qubit[2] q; reset q; let a = q[0:1]; x a; bit[2] result = measure q;
