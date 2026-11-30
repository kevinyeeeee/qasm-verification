OPENQASM 3.0;
// expect result bool false
include "stdgates.inc";
qubit q; reset q; x q; x q; y q; y q; z q; z q; h q; h q; s q; sdg q; t q; tdg q; bit result = measure q;
