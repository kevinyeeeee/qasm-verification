OPENQASM 3.0;
// expect result bool true
input bool choose; bit[8] value = "00000000"; if (choose) { value[7] = bit(true); } bool result = bool(value[7]) == choose;
