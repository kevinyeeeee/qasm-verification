OPENQASM 3.0;
// expect count integer 8
// expect same bool true
// Check observable register operations, not just the internal numeric encoding.
int[8] a = -1;
bit[8] bits = bit[8](a);
uint count = popcount(bits);
bool same = bits == "11111111";
