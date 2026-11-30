OPENQASM 3.0;
// expect result integer 65535
// Explicit widths separate operand promotion from representation promotion.
uint[8] a = uint[8]("11111111"); uint[16] b = 256; uint[16] result = a-b;
