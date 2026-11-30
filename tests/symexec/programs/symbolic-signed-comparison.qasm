OPENQASM 3.0;
// expect result bool true
bit[4] bits = "1111"; int[4] a = int[4](bits); int[4] b = 1; bool result = a < b;
