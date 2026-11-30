OPENQASM 3.0;
// expect result bool true
// A symbolic predicate forces the slice-update path on a concrete zero register.
input bool choose;
bit[8] bits = bit[8](uint[8](0));
if (choose) { bits[7] = bit(true); }
bool result = bool(bits[7]) == choose;
