OPENQASM 3.0;
include "stdgates.inc";
const uint n = 4;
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

@pre ctl ~> |c:bit>, q ~> |a:uint[n]>, r ~> |b:uint[n]>, anc ~> |0>
@post ctl ~> |c>, q ~> |a>, r ~> |b - c*a>, anc ~> |0>
def ctrlInvCuccaro(qubit ctl, qubit[n] q, qubit[n] r, qubit anc) {
    ccx ctl, q[0], r[0];
    maj q[0], r[0], anc;                // Forward MAJ ripple
    for uint i in [1:n-2] {
        ccx ctl, q[i-1], r[i];
        ccx ctl, q[i], r[i];
        maj q[i],r[i],q[i-1];
    }
    ccx ctl, q[n-2], r[n-1];
    ccx ctl, q[n-1], r[n-1];
    for uint t in [2:n-1] {           // Reverse UMA ripple
        uint i = n - t;
        inv @ maj q[i], r[i], q[i-1];
    }
    inv @ maj q[0], r[0], anc;
}


@pre q ~> |a:uint[n]>, r ~> |b:uint[n]>, cmp ~> |c:bit>, anc ~> |0>
@post q ~> |a>, r ~> |b>, cmp ~> |c + (a <= b)>, anc ~> |0>
def comparator(qubit[n] q, qubit[n] r, qubit cmp, qubit anc) {
  // Complement q
  for uint i in [0:n-1] {
    x q[i];
  }
  // Reverse addition to compute high order bit
  x anc;
  maj q[0], r[0], anc;
  for uint i in [1:n-1] {
    maj q[i], r[i], q[i-1];
  }
  // Copy high-order bit
  cx q[n-1],cmp;
  // Uncompute
  for uint i in [1:n-1] {
    inv @ maj q[n-i], r[n-i], q[n-i-1];
  }
  inv @ maj q[0], r[0], anc;
  x anc;
  for uint i in [0:n-1] {
    x q[i];
  }
}

@pre m ~> |M:uint[n]{M > 1}>, q ~> |a:uint[n]{a < 2*M}>, cmp ~> |0>, anc ~> |0>
@post m ~> |M>, q ~> |a % M>, cmp ~> |(a >= M)>, anc ~> |0>
def modRed(qubit[n] q, qubit[n] m, qubit cmp, qubit anc) {
  // Compare
  comparator(m,q,cmp,anc);

  // Controlled subtraction
  ctrlInvCuccaro(cmp,m,q,anc);
}
