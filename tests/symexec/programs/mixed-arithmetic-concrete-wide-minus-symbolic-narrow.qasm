OPENQASM 3.0;
// expect result integer 255
// Explicit widths separate operand promotion from representation promotion.
uint[16] a = 256; uint[8] b = uint[8]("00000001"); uint[16] result = a-b;
