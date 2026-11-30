OPENQASM 3.0;
// expect result integer 255
// Explicit widths separate operand promotion from representation promotion.
uint[16] a = uint[16]("0000000100000000"); uint[8] b = uint[8]("00000001"); uint[16] result = a-b;
