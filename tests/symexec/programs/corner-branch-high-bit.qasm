OPENQASM 3.0;
// expect result bool true
input bool choose; uint[8] value = 0; if (choose) { value = 128; } bool result = bool(value) == choose;
