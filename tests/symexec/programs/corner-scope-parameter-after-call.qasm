OPENQASM 3.0;
// expect result integer 1
def inner() {} def outer(int a) { inner(); a = 9; } int result = 1; outer(result);
