const uint n = 10;

def majority(bool a, bool b, bool c) -> bool {
  return (a&&b) ^ (a&&c) ^ (b&&c);
}

@pre q ~> |a:bit>, r ~> |b:bit>, s ~> |c:bit>
@post q ~> |majority(a, b, c)>, r ~> |a + b>, s ~> |a + c>
gate maj q, r, s {
  cx q, r;
  cx q, s;
  ccx s, r, q;
}

//@pre    q ~>  |majority(a,b,c)>, r ~>  |a+b>, s ~>  |a+c>
//@post   q ~>  |a>, r ~>  |a+b+c>, s ~>  |c>
gate uma q, r, s {
  ccx s, r, q;
  cx q, s;
  cx s, r;
}

@pre q ~> |a:uint[n]>, r ~> |b:uint[n]>, anc ~> |0>
@post q ~> |a>, r ~> |a+b>, anc ~> |0>
def cuccaro(qubit[n] q, qubit[n] r, qubit anc) {
    maj q[0], r[0], anc;                // Forward MAJ ripple
    for uint i in [1:n-2] {
        maj q[i],r[i],q[i-1];
    }
    cx q[n-2], r[n-1];
    cx q[n-1], r[n-1];
    for uint t in [2:n-1] {           // Reverse UMA ripple
        uint i = n - t;
        uma q[i], r[i], q[i-1];
    }
    uma q[0], r[0], anc;
}

@pre ctl ~> |c:bit>, q ~> |a:uint[n]>, r ~> |b:uint[n]>, anc ~> |0>
@post ctl ~> |c>, q ~> |a>, r ~> |b + c*a>, anc ~> |0>
def cCuccaro(qubit ctl, qubit[n] q, qubit[n] r, qubit anc) {
    maj q[0], r[0], anc;                // Forward MAJ ripple
    for uint i in [1:n-2] {
        maj q[i],r[i],q[i-1];
    }
    ccx ctl, q[n-2], r[n-1];
    ccx ctl, q[n-1], r[n-1];
    for uint t in [2:n-1] {           // Reverse UMA ripple
        uint i = n - t;
        inv @ maj q[i], r[i], q[i-1];
        ccx ctl, q[i-1], r[i];
        ccx ctl, q[i], r[i];
    }
    inv @ maj q[0], r[0], anc;
    ccx ctl, q[0], r[0];
}

@pre q ~> |a:uint[n]>, (r, carry) ~> |b:uint[n+1]>, anc ~> |0>
@post q ~> |a>, (r, carry) ~> |b+a>, anc ~> |0>
def cuccaro_carry(qubit[n] q, qubit[n] r, qubit anc, qubit carry) {
    maj q[0], r[0], anc;                // Forward MAJ ripple
    for uint i in [1:n-1] {
        maj q[i],r[i],q[i-1];
    }
    cx q[n-1], carry;                     // Copy final carry s_n to carry
    for uint t in [1:n-1] {           // Reverse UMA ripple
        uint i = n - t;
        uma q[i], r[i], q[i-1];
    }
    uma q[0], r[0], anc;
}
