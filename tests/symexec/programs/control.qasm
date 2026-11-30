OPENQASM 3.0;
// expect result integer 3
include "stdgates.inc"; qubit[2] q; reset q; x q[0]; ctrl @ x q[0],q[1]; bit[2] result = measure q;
