OPENQASM 3.0;
// expect result bool false
include "stdgates.inc";
qubit[2] q; reset q; h q[0]; cy q[0],q[1]; sdg q[0]; cx q[0],q[1]; h q[0]; bit result = measure q[0];
