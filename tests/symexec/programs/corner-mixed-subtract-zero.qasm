OPENQASM 3.0;
// expect result integer 32768
uint[16] a = uint[16]("1000000000000000"); uint[8] b = 0; uint[16] result = a-b;
