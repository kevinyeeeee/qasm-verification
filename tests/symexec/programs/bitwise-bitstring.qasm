OPENQASM 3.0;
// expect result integer 175
bit[8] a = "10101010"; bit[8] b = "00001111"; bit[8] result = (a & b) | (a ^ b);
