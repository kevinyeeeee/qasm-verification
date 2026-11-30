OPENQASM 3.0;
// expect result integer 128
input bool choose; uint[8] value = 128; if (choose) { if (choose == false) { value = 1; } } uint[8] result = value;
