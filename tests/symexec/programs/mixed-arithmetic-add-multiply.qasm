OPENQASM 3.0;
// expect result integer 514
// Explicit widths separate operand promotion from representation promotion.
uint[8] a = uint[8]("11111111"); uint[16] b = 2; uint[16] result = (a+b)*b;
