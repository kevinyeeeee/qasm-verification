OPENQASM 3.0;
// expect result integer 128
uint[8] a = 0; uint[8] b = uint[8]("10000000"); a = b; uint[8] result = a;
