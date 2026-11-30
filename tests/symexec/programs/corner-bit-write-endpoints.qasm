OPENQASM 3.0;
// expect result integer 129
bit[8] a = "00000000"; a[7] = bit(true); a[0] = bit(true); bit[8] result = a;
