OPENQASM 3.0;
// expect result integer -128
uint[8] a = uint[8]("10000000"); int[8] b = int[8](a); int[16] result = int[16](b);
