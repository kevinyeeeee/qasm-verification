OPENQASM 3.0;

include "stdgates.inc";

const uint n = 6;

@pre q ~> |qval:bit>, r ~> |rval:bit>, s ~> |tval:bit>
@post q ~> |qval*rval+qval*tval+rval*tval>, r ~> |qval+rval>, s ~> |qval+tval>
gate maj q, r, s {                  // In-place majority
  cx q, r;
  cx q, s;
  ccx s, r, q;                      // q=|x+(x+y)*(x+z)>
}

gate uma q, r, s{                   // Unmajority and add (2-CNOT form)
  ccx s, r, q;
  cx q, s;
  cx s, r;
}

@pre q ~> |a:uint[n]>, r ~> |b:uint[n]>, target ~> |0>, anc ~> |0>
@post q ~> |a>, r ~> |b>, target ~> |a*b>, anc ~> |0>
def oopMult(qubit[n] q, qubit[n] r, qubit[n] target, qubit anc) {
  for uint j in [0:n-2] {
    // controlled add (r[j], q[0:n-j-1], target[j:n-1])
    uint m = n - j;

    maj q[0], target[j], anc;
    for uint i in [1:m-2] {
      maj q[i],target[i+j],q[i-1];
    }
    ccx r[j], q[m-2], target[n-1];
    ccx r[j], q[m-1], target[n-1];
    for uint t in [2:m-1] {
      uint i = m - t;
      inv @ maj q[i], target[i+j], q[i-1];
      ccx r[j], q[i-1], target[i+j];
      ccx r[j], q[i], target[i+j];
    }
    inv @ maj q[0], target[j], anc;
    ccx r[j], q[0], target[j];
  }

  ccx r[n-1], q[0], target[n-1];
}

@pre a % 2 == 1, q ~> |b:uint[n]>, r ~> |0>, anc ~> |0>
@post q ~> |b>, r ~> |a*b>, anc ~> |0>
def constOopMult(uint[n] a, qubit[n] q, qubit[n] r, qubit anc) {
  for uint j in [0:n-2] {
    uint m = n - j;
    if (a[j] == 1) {
      maj q[0], r[j], anc;                // Forward MAJ ripple
      for uint i in [1:m-2] {
        maj q[i],r[i+j],q[i-1];
      }
      cx q[m-2], r[n-1];
      cx q[m-1], r[n-1];
      for uint t in [2:m-1] {           // Reverse UMA ripple
        uma q[m-t], r[m-t+j], q[m-t-1];
      }
      uma q[0], r[j], anc;
    }
  }
  if (a[n-1] == 1) {cx q[0], r[n-1];}
}

@pre a % 2 == 1, q ~> |b:uint[n]>, r ~> |c:uint[n]>, anc ~> |0>
@post q ~> |b>, r ~> |c-a*b>, anc ~> |0>
def constUnmult(uint[n] a, qubit[n] q, qubit[n] r, qubit anc) {
  if (a[n-1] == 1) {cx q[0], r[n-1]; }
  for uint k in [0:n-2] {
    uint j = n-2-k;
    uint m = n - j;
    if (a[j] == 1) {cx q[0], r[j];}
    maj q[0], r[j], anc;
    for uint i in [1:m-2] {
        if (a[j] == 1) {
          cx q[i-1], r[i+j];
          cx q[i], r[i+j];
        }
        maj q[i], r[i+j], q[i-1];
    }
    if (a[j] == 1) {
      cx q[m-2], r[n-1];
      cx q[m-1], r[n-1];
    }
    for uint i in [1:m-2] {
        uint f = m-1-i;
        inv @ maj q[f],r[f+j],q[f-1];
    }
    inv @ maj q[0], r[j], anc;
  }
}

@pre q ~> |a:uint[n]>, r ~> |b:uint[n]>
@post q ~> |b>, r ~> |a>
def SWAP(qubit[n] q, qubit[n] r) {
  for uint i in [0:n-1] { swap q[i], r[i]; }
}

@pre ctl ~> |c:bit>, q ~> |a:uint[n]>, r ~> |b:uint[n]>
@post ctl ~> |c>, q ~> |c*b + (~c)*a>, r ~> |c*a + (~c)*b>
def cSWAP(qubit ctl, qubit[n] q, qubit[n] r) {
  for uint i in [0:n-1] { ctrl @ swap ctl, q[i], r[i]; }
}

def minv(uint[n] a)-> uint[n] {
  uint[n] ret = 1;
  for uint i in [1:2**n]{
    if ((a * i) % 2**n == 1){
      ret = i;
    }
  }
  return ret;
}

@pre a % 2 == 1
@post ret ~> 1
def check(uint[n] a) -> uint[n] {
  uint[n] result = a * minv(a);
  return result;
}

@pre a % 2 == 1, q ~> |b:uint[n]>, r ~> |0>, anc ~> |0>
@post q ~> |b*a>, r ~> |0>, anc ~> |0>
def inPlaceMult(uint[n] a, qubit[n] q, qubit[n] r, qubit anc) {
  constOopMult(a, q, r, anc);
  SWAP(q, r);
  constUnmult(minv(a), q, r, anc);
}

@pre a % 2 == 1, ctl ~> |c:bit>, q ~> |b:uint[n]>, r ~> |0>, work ~> |0>, anc ~> |0>
@post ctl ~> |c>, q ~> |c*b*a + (~c)*b>, r ~> |0>, work ~> |0>, anc ~> |0>
def cMult(qubit ctl, uint[n] a, qubit[n] q, qubit[n] r, qubit[n] work, qubit anc) {
  x ctl;
  cSWAP(ctl, q, r);
  inPlaceMult(a, q, work, anc);
  cSWAP(ctl, q, r);
  x ctl;
}

@pre a % 2 == 1, q ~> |b:uint[n]>, r ~> |0>, dummy ~> |0>, work ~> |0>, anc ~> |0>
@post q ~> |b>, r ~> |a^b>, dummy ~> |0>, work ~> |0>, anc ~> |0>
def modExp(uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit anc) {
  uint[n] power = a;
  x r[0];
  for int i in [0:n-1] {
    cMult(q[i], power, r, dummy, work, anc);
    power = power * power;
  }
}

@pre q ~> |qval:uint[n]>
@post q ~> sum{rval:uint[n]}.exp(-2*qval*rval/(2^n))|rval>
def iqft(qubit[n] q) {
    for int i in [0:(n/2)-1] {
      swap q[i], q[n-1-i];
    }
    for int i in [0:n-1] {
        h q[i];
        for int j in [i+1:n-1] {
            cp(-2*pi/(2**(j-i+1))) q[i], q[j];
        }
    }
}

def order(uint[n] a) -> uint[n] {
  uint[n] current = 1;
  uint[n] ret = 0;
  uint[n] flag = 0;
  for uint i in [1:(2**n)-1] {
    current = (current * a) % 2**n;
    if (current == 1 && flag == 0) {
      ret = uint[n](i);
      flag = 1;
    }
  }
  return ret;
}

@pre a % 2 == 1, a != 1
@post ret ~> 1
def checkOrd(uint[n] a) -> uint[n] {
  uint[n] tmp = 0;
  tmp = order(a);
  uint[n] result = 1;
  for uint i in [1:2**n-1] {
    if (uint[n](i) <= tmp) {
      result = result * a;
    }
  }
  return result;
}

@pre a % 2 == 1, a != 1, q ~> |order(a)>, r ~> |0>, dummy ~> |0>, work ~> |0>, anc ~> |0>
@post q ~> |order(a)>, r ~> |1>
def checkModExp(uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit anc) {
  modExp(a, q, r, dummy, work, anc);
}

@pre a % 2 == 1, q ~> |0>, r ~> |0>, dummy ~> |0>, work ~> |0>, anc ~> |0>
@post (q, r) ~> sum{b:uint[n]}.sum{c:uint[n]}.exp(-2*b*c/(2^n))|c, a^b>
def shor(uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit anc) {
  h q;
  modExp(a, q, r, dummy, work, anc);
  iqft(q);
}


@pre a % 2 == 1, a != 1, q ~> |0>, r ~> |0>, dummy ~> |0>, work ~> |0>, anc ~> |0>
@post ret ~> 0
def checkShor(uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit anc) -> uint[n] {
  shor(a, q, r, dummy, work, anc);

  uint[n] cc = 0;
  cc = measure r;
  uint[n] result = measure q;

  result = result % (2**n / order(a));
  return result;
}
