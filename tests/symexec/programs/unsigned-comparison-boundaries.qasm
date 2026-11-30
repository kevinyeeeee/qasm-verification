OPENQASM 3.0;
// expect r_eq_0_0 bool true
// expect r_lt_0_0 bool false
// expect r_le_0_0 bool true
// expect r_gt_0_0 bool false
// expect r_ge_0_0 bool true
// expect r_eq_0_1 bool false
// expect r_lt_0_1 bool true
// expect r_le_0_1 bool true
// expect r_gt_0_1 bool false
// expect r_ge_0_1 bool false
// expect r_eq_0_2 bool false
// expect r_lt_0_2 bool true
// expect r_le_0_2 bool true
// expect r_gt_0_2 bool false
// expect r_ge_0_2 bool false
// expect r_eq_0_3 bool false
// expect r_lt_0_3 bool true
// expect r_le_0_3 bool true
// expect r_gt_0_3 bool false
// expect r_ge_0_3 bool false
// expect r_eq_0_4 bool false
// expect r_lt_0_4 bool true
// expect r_le_0_4 bool true
// expect r_gt_0_4 bool false
// expect r_ge_0_4 bool false
// expect r_eq_0_5 bool false
// expect r_lt_0_5 bool true
// expect r_le_0_5 bool true
// expect r_gt_0_5 bool false
// expect r_ge_0_5 bool false
// expect r_eq_0_6 bool false
// expect r_lt_0_6 bool true
// expect r_le_0_6 bool true
// expect r_gt_0_6 bool false
// expect r_ge_0_6 bool false
// expect r_eq_1_0 bool false
// expect r_lt_1_0 bool false
// expect r_le_1_0 bool false
// expect r_gt_1_0 bool true
// expect r_ge_1_0 bool true
// expect r_eq_1_1 bool true
// expect r_lt_1_1 bool false
// expect r_le_1_1 bool true
// expect r_gt_1_1 bool false
// expect r_ge_1_1 bool true
// expect r_eq_1_2 bool false
// expect r_lt_1_2 bool true
// expect r_le_1_2 bool true
// expect r_gt_1_2 bool false
// expect r_ge_1_2 bool false
// expect r_eq_1_3 bool false
// expect r_lt_1_3 bool true
// expect r_le_1_3 bool true
// expect r_gt_1_3 bool false
// expect r_ge_1_3 bool false
// expect r_eq_1_4 bool false
// expect r_lt_1_4 bool true
// expect r_le_1_4 bool true
// expect r_gt_1_4 bool false
// expect r_ge_1_4 bool false
// expect r_eq_1_5 bool false
// expect r_lt_1_5 bool true
// expect r_le_1_5 bool true
// expect r_gt_1_5 bool false
// expect r_ge_1_5 bool false
// expect r_eq_1_6 bool false
// expect r_lt_1_6 bool true
// expect r_le_1_6 bool true
// expect r_gt_1_6 bool false
// expect r_ge_1_6 bool false
// expect r_eq_2_0 bool false
// expect r_lt_2_0 bool false
// expect r_le_2_0 bool false
// expect r_gt_2_0 bool true
// expect r_ge_2_0 bool true
// expect r_eq_2_1 bool false
// expect r_lt_2_1 bool false
// expect r_le_2_1 bool false
// expect r_gt_2_1 bool true
// expect r_ge_2_1 bool true
// expect r_eq_2_2 bool true
// expect r_lt_2_2 bool false
// expect r_le_2_2 bool true
// expect r_gt_2_2 bool false
// expect r_ge_2_2 bool true
// expect r_eq_2_3 bool false
// expect r_lt_2_3 bool true
// expect r_le_2_3 bool true
// expect r_gt_2_3 bool false
// expect r_ge_2_3 bool false
// expect r_eq_2_4 bool false
// expect r_lt_2_4 bool true
// expect r_le_2_4 bool true
// expect r_gt_2_4 bool false
// expect r_ge_2_4 bool false
// expect r_eq_2_5 bool false
// expect r_lt_2_5 bool true
// expect r_le_2_5 bool true
// expect r_gt_2_5 bool false
// expect r_ge_2_5 bool false
// expect r_eq_2_6 bool false
// expect r_lt_2_6 bool true
// expect r_le_2_6 bool true
// expect r_gt_2_6 bool false
// expect r_ge_2_6 bool false
// expect r_eq_3_0 bool false
// expect r_lt_3_0 bool false
// expect r_le_3_0 bool false
// expect r_gt_3_0 bool true
// expect r_ge_3_0 bool true
// expect r_eq_3_1 bool false
// expect r_lt_3_1 bool false
// expect r_le_3_1 bool false
// expect r_gt_3_1 bool true
// expect r_ge_3_1 bool true
// expect r_eq_3_2 bool false
// expect r_lt_3_2 bool false
// expect r_le_3_2 bool false
// expect r_gt_3_2 bool true
// expect r_ge_3_2 bool true
// expect r_eq_3_3 bool true
// expect r_lt_3_3 bool false
// expect r_le_3_3 bool true
// expect r_gt_3_3 bool false
// expect r_ge_3_3 bool true
// expect r_eq_3_4 bool false
// expect r_lt_3_4 bool true
// expect r_le_3_4 bool true
// expect r_gt_3_4 bool false
// expect r_ge_3_4 bool false
// expect r_eq_3_5 bool false
// expect r_lt_3_5 bool true
// expect r_le_3_5 bool true
// expect r_gt_3_5 bool false
// expect r_ge_3_5 bool false
// expect r_eq_3_6 bool false
// expect r_lt_3_6 bool true
// expect r_le_3_6 bool true
// expect r_gt_3_6 bool false
// expect r_ge_3_6 bool false
// expect r_eq_4_0 bool false
// expect r_lt_4_0 bool false
// expect r_le_4_0 bool false
// expect r_gt_4_0 bool true
// expect r_ge_4_0 bool true
// expect r_eq_4_1 bool false
// expect r_lt_4_1 bool false
// expect r_le_4_1 bool false
// expect r_gt_4_1 bool true
// expect r_ge_4_1 bool true
// expect r_eq_4_2 bool false
// expect r_lt_4_2 bool false
// expect r_le_4_2 bool false
// expect r_gt_4_2 bool true
// expect r_ge_4_2 bool true
// expect r_eq_4_3 bool false
// expect r_lt_4_3 bool false
// expect r_le_4_3 bool false
// expect r_gt_4_3 bool true
// expect r_ge_4_3 bool true
// expect r_eq_4_4 bool true
// expect r_lt_4_4 bool false
// expect r_le_4_4 bool true
// expect r_gt_4_4 bool false
// expect r_ge_4_4 bool true
// expect r_eq_4_5 bool false
// expect r_lt_4_5 bool true
// expect r_le_4_5 bool true
// expect r_gt_4_5 bool false
// expect r_ge_4_5 bool false
// expect r_eq_4_6 bool false
// expect r_lt_4_6 bool true
// expect r_le_4_6 bool true
// expect r_gt_4_6 bool false
// expect r_ge_4_6 bool false
// expect r_eq_5_0 bool false
// expect r_lt_5_0 bool false
// expect r_le_5_0 bool false
// expect r_gt_5_0 bool true
// expect r_ge_5_0 bool true
// expect r_eq_5_1 bool false
// expect r_lt_5_1 bool false
// expect r_le_5_1 bool false
// expect r_gt_5_1 bool true
// expect r_ge_5_1 bool true
// expect r_eq_5_2 bool false
// expect r_lt_5_2 bool false
// expect r_le_5_2 bool false
// expect r_gt_5_2 bool true
// expect r_ge_5_2 bool true
// expect r_eq_5_3 bool false
// expect r_lt_5_3 bool false
// expect r_le_5_3 bool false
// expect r_gt_5_3 bool true
// expect r_ge_5_3 bool true
// expect r_eq_5_4 bool false
// expect r_lt_5_4 bool false
// expect r_le_5_4 bool false
// expect r_gt_5_4 bool true
// expect r_ge_5_4 bool true
// expect r_eq_5_5 bool true
// expect r_lt_5_5 bool false
// expect r_le_5_5 bool true
// expect r_gt_5_5 bool false
// expect r_ge_5_5 bool true
// expect r_eq_5_6 bool false
// expect r_lt_5_6 bool true
// expect r_le_5_6 bool true
// expect r_gt_5_6 bool false
// expect r_ge_5_6 bool false
// expect r_eq_6_0 bool false
// expect r_lt_6_0 bool false
// expect r_le_6_0 bool false
// expect r_gt_6_0 bool true
// expect r_ge_6_0 bool true
// expect r_eq_6_1 bool false
// expect r_lt_6_1 bool false
// expect r_le_6_1 bool false
// expect r_gt_6_1 bool true
// expect r_ge_6_1 bool true
// expect r_eq_6_2 bool false
// expect r_lt_6_2 bool false
// expect r_le_6_2 bool false
// expect r_gt_6_2 bool true
// expect r_ge_6_2 bool true
// expect r_eq_6_3 bool false
// expect r_lt_6_3 bool false
// expect r_le_6_3 bool false
// expect r_gt_6_3 bool true
// expect r_ge_6_3 bool true
// expect r_eq_6_4 bool false
// expect r_lt_6_4 bool false
// expect r_le_6_4 bool false
// expect r_gt_6_4 bool true
// expect r_ge_6_4 bool true
// expect r_eq_6_5 bool false
// expect r_lt_6_5 bool false
// expect r_le_6_5 bool false
// expect r_gt_6_5 bool true
// expect r_ge_6_5 bool true
// expect r_eq_6_6 bool true
// expect r_lt_6_6 bool false
// expect r_le_6_6 bool true
// expect r_gt_6_6 bool false
// expect r_ge_6_6 bool true
uint[4] a0 = uint[4]("0000");
uint[4] a1 = uint[4]("0001");
uint[4] a2 = uint[4]("0010");
uint[4] a3 = uint[4]("0111");
uint[4] a4 = uint[4]("1000");
uint[4] a5 = uint[4]("1110");
uint[4] a6 = uint[4]("1111");
bool r_eq_0_0 = a0 == a0;
bool r_lt_0_0 = a0 < a0;
bool r_le_0_0 = a0 <= a0;
bool r_gt_0_0 = a0 > a0;
bool r_ge_0_0 = a0 >= a0;
bool r_eq_0_1 = a0 == a1;
bool r_lt_0_1 = a0 < a1;
bool r_le_0_1 = a0 <= a1;
bool r_gt_0_1 = a0 > a1;
bool r_ge_0_1 = a0 >= a1;
bool r_eq_0_2 = a0 == a2;
bool r_lt_0_2 = a0 < a2;
bool r_le_0_2 = a0 <= a2;
bool r_gt_0_2 = a0 > a2;
bool r_ge_0_2 = a0 >= a2;
bool r_eq_0_3 = a0 == a3;
bool r_lt_0_3 = a0 < a3;
bool r_le_0_3 = a0 <= a3;
bool r_gt_0_3 = a0 > a3;
bool r_ge_0_3 = a0 >= a3;
bool r_eq_0_4 = a0 == a4;
bool r_lt_0_4 = a0 < a4;
bool r_le_0_4 = a0 <= a4;
bool r_gt_0_4 = a0 > a4;
bool r_ge_0_4 = a0 >= a4;
bool r_eq_0_5 = a0 == a5;
bool r_lt_0_5 = a0 < a5;
bool r_le_0_5 = a0 <= a5;
bool r_gt_0_5 = a0 > a5;
bool r_ge_0_5 = a0 >= a5;
bool r_eq_0_6 = a0 == a6;
bool r_lt_0_6 = a0 < a6;
bool r_le_0_6 = a0 <= a6;
bool r_gt_0_6 = a0 > a6;
bool r_ge_0_6 = a0 >= a6;
bool r_eq_1_0 = a1 == a0;
bool r_lt_1_0 = a1 < a0;
bool r_le_1_0 = a1 <= a0;
bool r_gt_1_0 = a1 > a0;
bool r_ge_1_0 = a1 >= a0;
bool r_eq_1_1 = a1 == a1;
bool r_lt_1_1 = a1 < a1;
bool r_le_1_1 = a1 <= a1;
bool r_gt_1_1 = a1 > a1;
bool r_ge_1_1 = a1 >= a1;
bool r_eq_1_2 = a1 == a2;
bool r_lt_1_2 = a1 < a2;
bool r_le_1_2 = a1 <= a2;
bool r_gt_1_2 = a1 > a2;
bool r_ge_1_2 = a1 >= a2;
bool r_eq_1_3 = a1 == a3;
bool r_lt_1_3 = a1 < a3;
bool r_le_1_3 = a1 <= a3;
bool r_gt_1_3 = a1 > a3;
bool r_ge_1_3 = a1 >= a3;
bool r_eq_1_4 = a1 == a4;
bool r_lt_1_4 = a1 < a4;
bool r_le_1_4 = a1 <= a4;
bool r_gt_1_4 = a1 > a4;
bool r_ge_1_4 = a1 >= a4;
bool r_eq_1_5 = a1 == a5;
bool r_lt_1_5 = a1 < a5;
bool r_le_1_5 = a1 <= a5;
bool r_gt_1_5 = a1 > a5;
bool r_ge_1_5 = a1 >= a5;
bool r_eq_1_6 = a1 == a6;
bool r_lt_1_6 = a1 < a6;
bool r_le_1_6 = a1 <= a6;
bool r_gt_1_6 = a1 > a6;
bool r_ge_1_6 = a1 >= a6;
bool r_eq_2_0 = a2 == a0;
bool r_lt_2_0 = a2 < a0;
bool r_le_2_0 = a2 <= a0;
bool r_gt_2_0 = a2 > a0;
bool r_ge_2_0 = a2 >= a0;
bool r_eq_2_1 = a2 == a1;
bool r_lt_2_1 = a2 < a1;
bool r_le_2_1 = a2 <= a1;
bool r_gt_2_1 = a2 > a1;
bool r_ge_2_1 = a2 >= a1;
bool r_eq_2_2 = a2 == a2;
bool r_lt_2_2 = a2 < a2;
bool r_le_2_2 = a2 <= a2;
bool r_gt_2_2 = a2 > a2;
bool r_ge_2_2 = a2 >= a2;
bool r_eq_2_3 = a2 == a3;
bool r_lt_2_3 = a2 < a3;
bool r_le_2_3 = a2 <= a3;
bool r_gt_2_3 = a2 > a3;
bool r_ge_2_3 = a2 >= a3;
bool r_eq_2_4 = a2 == a4;
bool r_lt_2_4 = a2 < a4;
bool r_le_2_4 = a2 <= a4;
bool r_gt_2_4 = a2 > a4;
bool r_ge_2_4 = a2 >= a4;
bool r_eq_2_5 = a2 == a5;
bool r_lt_2_5 = a2 < a5;
bool r_le_2_5 = a2 <= a5;
bool r_gt_2_5 = a2 > a5;
bool r_ge_2_5 = a2 >= a5;
bool r_eq_2_6 = a2 == a6;
bool r_lt_2_6 = a2 < a6;
bool r_le_2_6 = a2 <= a6;
bool r_gt_2_6 = a2 > a6;
bool r_ge_2_6 = a2 >= a6;
bool r_eq_3_0 = a3 == a0;
bool r_lt_3_0 = a3 < a0;
bool r_le_3_0 = a3 <= a0;
bool r_gt_3_0 = a3 > a0;
bool r_ge_3_0 = a3 >= a0;
bool r_eq_3_1 = a3 == a1;
bool r_lt_3_1 = a3 < a1;
bool r_le_3_1 = a3 <= a1;
bool r_gt_3_1 = a3 > a1;
bool r_ge_3_1 = a3 >= a1;
bool r_eq_3_2 = a3 == a2;
bool r_lt_3_2 = a3 < a2;
bool r_le_3_2 = a3 <= a2;
bool r_gt_3_2 = a3 > a2;
bool r_ge_3_2 = a3 >= a2;
bool r_eq_3_3 = a3 == a3;
bool r_lt_3_3 = a3 < a3;
bool r_le_3_3 = a3 <= a3;
bool r_gt_3_3 = a3 > a3;
bool r_ge_3_3 = a3 >= a3;
bool r_eq_3_4 = a3 == a4;
bool r_lt_3_4 = a3 < a4;
bool r_le_3_4 = a3 <= a4;
bool r_gt_3_4 = a3 > a4;
bool r_ge_3_4 = a3 >= a4;
bool r_eq_3_5 = a3 == a5;
bool r_lt_3_5 = a3 < a5;
bool r_le_3_5 = a3 <= a5;
bool r_gt_3_5 = a3 > a5;
bool r_ge_3_5 = a3 >= a5;
bool r_eq_3_6 = a3 == a6;
bool r_lt_3_6 = a3 < a6;
bool r_le_3_6 = a3 <= a6;
bool r_gt_3_6 = a3 > a6;
bool r_ge_3_6 = a3 >= a6;
bool r_eq_4_0 = a4 == a0;
bool r_lt_4_0 = a4 < a0;
bool r_le_4_0 = a4 <= a0;
bool r_gt_4_0 = a4 > a0;
bool r_ge_4_0 = a4 >= a0;
bool r_eq_4_1 = a4 == a1;
bool r_lt_4_1 = a4 < a1;
bool r_le_4_1 = a4 <= a1;
bool r_gt_4_1 = a4 > a1;
bool r_ge_4_1 = a4 >= a1;
bool r_eq_4_2 = a4 == a2;
bool r_lt_4_2 = a4 < a2;
bool r_le_4_2 = a4 <= a2;
bool r_gt_4_2 = a4 > a2;
bool r_ge_4_2 = a4 >= a2;
bool r_eq_4_3 = a4 == a3;
bool r_lt_4_3 = a4 < a3;
bool r_le_4_3 = a4 <= a3;
bool r_gt_4_3 = a4 > a3;
bool r_ge_4_3 = a4 >= a3;
bool r_eq_4_4 = a4 == a4;
bool r_lt_4_4 = a4 < a4;
bool r_le_4_4 = a4 <= a4;
bool r_gt_4_4 = a4 > a4;
bool r_ge_4_4 = a4 >= a4;
bool r_eq_4_5 = a4 == a5;
bool r_lt_4_5 = a4 < a5;
bool r_le_4_5 = a4 <= a5;
bool r_gt_4_5 = a4 > a5;
bool r_ge_4_5 = a4 >= a5;
bool r_eq_4_6 = a4 == a6;
bool r_lt_4_6 = a4 < a6;
bool r_le_4_6 = a4 <= a6;
bool r_gt_4_6 = a4 > a6;
bool r_ge_4_6 = a4 >= a6;
bool r_eq_5_0 = a5 == a0;
bool r_lt_5_0 = a5 < a0;
bool r_le_5_0 = a5 <= a0;
bool r_gt_5_0 = a5 > a0;
bool r_ge_5_0 = a5 >= a0;
bool r_eq_5_1 = a5 == a1;
bool r_lt_5_1 = a5 < a1;
bool r_le_5_1 = a5 <= a1;
bool r_gt_5_1 = a5 > a1;
bool r_ge_5_1 = a5 >= a1;
bool r_eq_5_2 = a5 == a2;
bool r_lt_5_2 = a5 < a2;
bool r_le_5_2 = a5 <= a2;
bool r_gt_5_2 = a5 > a2;
bool r_ge_5_2 = a5 >= a2;
bool r_eq_5_3 = a5 == a3;
bool r_lt_5_3 = a5 < a3;
bool r_le_5_3 = a5 <= a3;
bool r_gt_5_3 = a5 > a3;
bool r_ge_5_3 = a5 >= a3;
bool r_eq_5_4 = a5 == a4;
bool r_lt_5_4 = a5 < a4;
bool r_le_5_4 = a5 <= a4;
bool r_gt_5_4 = a5 > a4;
bool r_ge_5_4 = a5 >= a4;
bool r_eq_5_5 = a5 == a5;
bool r_lt_5_5 = a5 < a5;
bool r_le_5_5 = a5 <= a5;
bool r_gt_5_5 = a5 > a5;
bool r_ge_5_5 = a5 >= a5;
bool r_eq_5_6 = a5 == a6;
bool r_lt_5_6 = a5 < a6;
bool r_le_5_6 = a5 <= a6;
bool r_gt_5_6 = a5 > a6;
bool r_ge_5_6 = a5 >= a6;
bool r_eq_6_0 = a6 == a0;
bool r_lt_6_0 = a6 < a0;
bool r_le_6_0 = a6 <= a0;
bool r_gt_6_0 = a6 > a0;
bool r_ge_6_0 = a6 >= a0;
bool r_eq_6_1 = a6 == a1;
bool r_lt_6_1 = a6 < a1;
bool r_le_6_1 = a6 <= a1;
bool r_gt_6_1 = a6 > a1;
bool r_ge_6_1 = a6 >= a1;
bool r_eq_6_2 = a6 == a2;
bool r_lt_6_2 = a6 < a2;
bool r_le_6_2 = a6 <= a2;
bool r_gt_6_2 = a6 > a2;
bool r_ge_6_2 = a6 >= a2;
bool r_eq_6_3 = a6 == a3;
bool r_lt_6_3 = a6 < a3;
bool r_le_6_3 = a6 <= a3;
bool r_gt_6_3 = a6 > a3;
bool r_ge_6_3 = a6 >= a3;
bool r_eq_6_4 = a6 == a4;
bool r_lt_6_4 = a6 < a4;
bool r_le_6_4 = a6 <= a4;
bool r_gt_6_4 = a6 > a4;
bool r_ge_6_4 = a6 >= a4;
bool r_eq_6_5 = a6 == a5;
bool r_lt_6_5 = a6 < a5;
bool r_le_6_5 = a6 <= a5;
bool r_gt_6_5 = a6 > a5;
bool r_ge_6_5 = a6 >= a5;
bool r_eq_6_6 = a6 == a6;
bool r_lt_6_6 = a6 < a6;
bool r_le_6_6 = a6 <= a6;
bool r_gt_6_6 = a6 > a6;
bool r_ge_6_6 = a6 >= a6;
