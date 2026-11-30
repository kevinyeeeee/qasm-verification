OPENQASM 3.0;
// expect result integer 1
bit[1] bits = "1"; bool b = bool(bits); int[8] result = int[8](b);
