OPENQASM 3.0;
// expect result integer 257
// Explicit widths separate operand promotion from representation promotion.
int[8] a = int[8]("11111111"); int[16] b = 256; int[16] result = b-a;
