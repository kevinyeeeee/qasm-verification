OPENQASM 3.0;
// expect result integer 6
int result = 0; for int i in [3:-1:1] { result += i; }
