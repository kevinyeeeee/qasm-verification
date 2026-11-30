OPENQASM 3.0;
// expect result bool true
bit[4] bits = "0001";
bit one = bit(true);
bool result = bits[0] == one;
