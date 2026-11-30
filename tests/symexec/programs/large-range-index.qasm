OPENQASM 3.0;
// expect result integer 1
int result = 0; for int[128] i in [18446744073709551616:18446744073709551616] { if (i == 18446744073709551616) { result = 1; } }
