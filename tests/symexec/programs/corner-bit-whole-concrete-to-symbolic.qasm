OPENQASM 3.0;
// expect result integer 0
bit[8] a = "11111111"; a = bit[8](uint[8](0)); bit[8] result = a;
