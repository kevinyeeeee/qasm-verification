OPENQASM 3.0;
// expect result integer 15
uint[4] a = uint[4]("1111"); uint[16] b = 256; uint[16] result = a%b;
