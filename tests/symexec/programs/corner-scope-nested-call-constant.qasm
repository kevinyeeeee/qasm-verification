OPENQASM 3.0;
// expect result integer 1
const int k = 1; def inner() {} def outer() { inner(); const int k = 2; } outer(); int result = k;
