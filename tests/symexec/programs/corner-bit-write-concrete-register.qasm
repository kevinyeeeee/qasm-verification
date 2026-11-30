OPENQASM 3.0;
// expect result integer 128
bit[8] a = bit[8](uint[8](0)); a[7] = bit(true); bit[8] result = a;
