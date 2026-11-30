OPENQASM 3.0;
// expect result integer 0
int result = 0; for int i in [1:3] { continue; result += i; }
