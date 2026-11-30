OPENQASM 3.0;
// expect result integer 1
int result = 0; for int i in [1:3] { result += i; break; }
