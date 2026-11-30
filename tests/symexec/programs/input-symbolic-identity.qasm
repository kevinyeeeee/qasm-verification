OPENQASM 3.0;
// expect result bool true
include "stdgates.inc";
input uint[4] data; bool result = data == data;
