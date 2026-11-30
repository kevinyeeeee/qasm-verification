OPENQASM 3.0;
// expect result integer 6
bit[4] a = "0000"; a[1:2] = "11"; bit[4] result = a;
