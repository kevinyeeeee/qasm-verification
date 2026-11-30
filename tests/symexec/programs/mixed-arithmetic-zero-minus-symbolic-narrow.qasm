OPENQASM 3.0;
// expect result integer 65281
// Explicit widths separate operand promotion from representation promotion.
uint[16] a = 0; uint[8] b = uint[8]("11111111"); uint[16] result = a-b;
