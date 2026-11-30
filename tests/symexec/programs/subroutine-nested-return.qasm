OPENQASM 3.0;
// expect result integer 4
def f(int a) -> int { if (a > 0) { return a; } return 0; } int result = f(4);
