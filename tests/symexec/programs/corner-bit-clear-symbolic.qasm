OPENQASM 3.0;
// expect result integer 126
bit[8] a = "11111111"; a[7] = bit(false); a[0] = bit(false); bit[8] result = a;
