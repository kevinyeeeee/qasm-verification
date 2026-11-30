OPENQASM 3.0;
// expect result integer -1
int[8] a = int[8]("11111111"); uint[8] b = uint[8](a); int[8] result = int[8](b);
