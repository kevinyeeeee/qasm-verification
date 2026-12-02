gate m1 q0, q1, q2, q3, q4 { x q0; z q1; z q2; x q3;      }
gate m2 q0, q1, q2, q3, q4 {      x q1; z q2; z q3; x q4; }
gate m3 q0, q1, q2, q3, q4 { x q0;      x q2; z q3; z q4; }
gate m4 q0, q1, q2, q3, q4 { z q0; x q1;      x q3; z q4; }

gate encode q0, q1, q2, q3, q4 {
  h q0;
  s q0;
  z q4;
  cz q0, q1;
  cz q0, q3;
  cy q0, q4;
  h q1;
  cz q1, q2;
  cz q1, q3;
  cx q1, q4;
  h q2;
  cz q2, q0;
  cz q2, q1;
  cx q2, q4;
  h q3;
  s q3;
  cz q3, q0;
  cz q3, q2;
  cy q3, q4;
}

def correct(uint[4] syndrome, qubit[5] q) {
  if (syndrome == 1) { x q[0]; }
  if (syndrome == 8) { x q[1]; }
  if (syndrome == 12) { x q[2]; }
  if (syndrome == 6) { x q[3]; }
  if (syndrome == 3) { x q[4]; }
  if (syndrome == 10) { z q[0]; }
  if (syndrome == 5) { z q[1]; }
  if (syndrome == 2) { z q[2]; }
  if (syndrome == 9) { z q[3]; }
  if (syndrome == 4) { z q[4]; }
  if (syndrome == 11) { y q[0]; }
  if (syndrome == 13) { y q[1]; }
  if (syndrome == 14) { y q[2]; }
  if (syndrome == 15) { y q[3]; }
  if (syndrome == 7) { y q[4]; }
}

def apply_error(bit[5] xErrors, bit[5] zErrors, qubit[5] q) {
  for int i in [0:4] {
    if (xErrors[i] == 1) { x q[i]; }
    if (zErrors[i] == 1) { z q[i]; }
  }
}

@pre anc ~> |0, 0, 0, 0>, q ~> |0, 0, 0, 0, r:bit>, popcount(xErrors) + popcount(zErrors) <= 1
@post q ~> |0, 0, 0, 0, r>
def err(qubit[5] q, qubit[4] anc, bit[5] xErrors, bit[5] zErrors) {
  encode q[0], q[1], q[2], q[3], q[4];

  apply_error(xErrors, zErrors, q);

  h anc;
  ctrl @ m1 anc[3], q[0], q[1], q[2], q[3], q[4];
  ctrl @ m2 anc[2], q[0], q[1], q[2], q[3], q[4];
  ctrl @ m3 anc[1], q[0], q[1], q[2], q[3], q[4];
  ctrl @ m4 anc[0], q[0], q[1], q[2], q[3], q[4];
  h anc;
  uint[4] syndrome = 0;
  syndrome = measure anc;

  correct(syndrome, q);
  inv @ encode q[0], q[1], q[2], q[3], q[4];
}
