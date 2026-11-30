OPENQASM 3.0;
// expect result integer 254
// Explicit widths separate operand promotion from representation promotion.
uint[16] a = uint[16]("0000000100000000"); uint[8] b = 1; uint[16] result = (a-b)-b;
