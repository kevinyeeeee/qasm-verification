OPENQASM 3.0;
// expect result bool true
include "stdgates.inc"; qubit q; reset q; h q; bit b = measure q; uint[8] a = uint[8](bool(b)); uint[8] c = 1; uint[8] d = a-c; uint[8] e = d+c; bool result = e == a;
