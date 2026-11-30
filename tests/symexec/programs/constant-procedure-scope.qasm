OPENQASM 3.0;
// expect result integer 1
const int k = 1; def f() { const int k = 2; } f(); int result = k;
