OPENQASM 3.0;
// expect result integer 175
uint[8] a = 170; uint[8] b = 15; uint[8] result = (a & b) | (a ^ b);
