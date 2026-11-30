OPENQASM 3.0;
// expect result bool true
input bool choose; uint[8] value = 128; if (choose) { value = 0; } bool result = bool(value) == (choose == false);
