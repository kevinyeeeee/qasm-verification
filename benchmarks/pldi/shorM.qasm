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

gate uma q, r, s {
  ccx s, r, q;
  cx q, s;
  cx s, r;
}

@pre ctl ~> |c:bit>, q ~> |a:uint[n]>, r ~> |b:uint[n]>
@post ctl ~> |c>, q ~> |c*b + (~c)*a>, r ~> |c*a + (~c)*b>
def cSWAP(qubit ctl, qubit[n] q, qubit[n] r) {
  for uint i in [0:n-1] { ctrl @ swap ctl, q[i], r[i]; }
}

@pre q ~> |a:uint[n]>, (r, carry) ~> |b:uint[n+1]>, anc ~> |0>
@post q ~> |a>, (r, carry) ~> |b+a>, anc ~> |0>
def cc(qubit[n] q, qubit[n] r, qubit carry, qubit anc) {
    maj q[0], r[0], anc;                // Forward MAJ ripple
    for uint i in [1:n-1] {
        maj q[i],r[i],q[i-1];
    }
    cx q[n-1], carry;
    for uint t in [1:n-1] {           // Reverse UMA ripple
        uma q[n - t], r[n - t], q[n - t - 1];
    }
    uma q[0], r[0], anc;
}

@pre q ~> |a:uint[n]>, (r, carry) ~> |b:uint[n+1]>, anc ~> |0>
@post q ~> |a>, (r, carry) ~> |b-a>, anc ~> |0>
def ccinv(qubit[n] q, qubit[n] r, qubit carry, qubit anc) {
    inv @ uma q[0], r[0], anc;
    for uint t in [1:n-1] {           // Reverse UMA ripple
        inv @ uma q[t], r[t], q[t-1];
    }
    cx q[n-1], carry;
    for uint i in [1:n-1] {
        inv @ maj q[n-i],r[n-i],q[n-i-1];
    }

    inv @ maj q[0], r[0], anc;                // Forward MAJ ripple
}

@pre ctl ~> |c:bit>, (q, carry) ~> |b:uint[n+1]>, anc ~> |0>, store ~> |0>
@post ctl ~> |c>, (q, carry) ~> |b+c*a>, anc ~> |0>, store ~> |0>
def cadd(qubit ctl, uint[n] a, qubit[n] q, qubit carry, qubit anc, qubit[n] store) {
    for uint j in [0:n-1] {
      if (a[j] == 1) { cx ctl, store[j]; }
    }

    maj store[0], q[0], anc;                // Forward MAJ ripple
    for uint i in [1:n-1] {
        maj store[i],q[i],store[i-1];
    }
    cx store[n-1], carry;
    for uint t in [1:n-1] {           // Reverse UMA ripple
        uma store[n - t], q[n - t], store[n - t - 1];
    }
    uma store[0], q[0], anc;

    for uint k in [0:n-1] {
      if (a[k] == 1) { cx ctl, store[k]; }
    }
}

@pre ctl ~> |c:bit>, (q, carry) ~> |b:uint[n+1]>, anc ~> |0>, store ~> |0>
@post ctl ~> |c>, (q, carry) ~> |b - c*a>, anc ~> |0>, store ~> |0>
def csub(qubit ctl, uint[n] a, qubit[n] q, qubit carry, qubit anc, qubit[n] store) {
    for uint i in [0:n-1] {
      if (a[i] == 1) { x store[i]; }
    }
    ccx ctl, store[0], q[0];
    maj store[0], q[0], anc;
    for uint i in [1:n-1] {
      ccx ctl, store[i-1], q[i];
      ccx ctl, store[i], q[i];
      maj store[i], q[i], store[i-1];
    }
    ccx ctl, store[n-1], carry;
    for uint t in [1:n-1] {           // Reverse UMA ripple
        inv @ maj store[n - t], q[n - t], store[n - t - 1];
    }
    inv @ maj store[0], q[0], anc;
    for uint i in [0:n-1] {
      if (a[i] == 1) { x store[i]; }
    }
}

@pre ctl ~> |c:bit>, (q, carry) ~> |b:uint[n+1]>, anc ~> |0>, store ~> |0>
@post ctl ~> |c>, (q, carry) ~> |b>, anc ~> |0>, store ~> |0>
def checkAddSub(qubit ctl, uint[n] a, qubit[n] q, qubit carry, qubit anc, qubit[n] store) {
  cadd(ctl,a,q,carry,anc,store);
  csub(ctl,a,q,carry,anc,store);
}

@pre ctl ~> |c:bit>, (q, carry) ~> |b:uint[n+1]>, anc ~> |0>, store ~> |0>
@post ctl ~> |c>, (q, carry) ~> |b>, anc ~> |0>, store ~> |0>
def checkSubAdd(qubit ctl, uint[n] a, qubit[n] q, qubit carry, qubit anc, qubit[n] store) {
  csub(ctl,a,q,carry,anc,store);
  cadd(ctl,a,q,carry,anc,store);
}

@pre r ~> |b:uint[n]>, cmp ~> |c:bit>, anc ~> |0>, store ~> |0>
@post r ~> |b>, cmp ~> |c + (M <= b)>, anc ~> |0>, store ~> |0>
def comparator_m(uint[n] M, qubit[n] r, qubit cmp, qubit anc, qubit[n] store) {

  for uint i in [0:n-1] {
    if (M[i] == 0) { x store[i]; }
  }
  // Reverse addition to compute high order bit
  x anc;
  maj store[0], r[0], anc;
  for uint i in [1:n-1] {
    maj store[i], r[i], store[i-1];
  }
  // Copy high-order bit
  cx store[n-1],cmp;
  // Uncompute
  for uint i in [1:n-1] {
    inv @ maj store[n-i], r[n-i], store[n-i-1];
  }
  inv @ maj store[0], r[0], anc;
  x anc;

  for uint i in [0:n-1] {
    if (M[i] == 0) { x store[i]; }
  }
}

@pre q ~> |a:uint[n]>, r ~> |b:uint[n]>, cmp ~> |c:bit>, anc ~> |0>
@post q ~> |a>, r ~> |b>, cmp ~> |c + (a < b)>, anc ~> |0>
def ncomparator(qubit[n] q, qubit[n] r, qubit cmp, qubit anc) {
  // Complement q
  for uint i in [0:n-1] {
    x q[i];
  }
  // Reverse addition to compute high order bit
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
  for uint i in [0:n-1] {
    x q[i];
  }
}

@pre M > 1, q ~> |a:uint[n]{a < M}>, r ~> |b:uint[n]{b < M}>, anc ~> |0, 0, 0>, store ~> |0>
@post q ~> |a>, r ~> |(a+b) % M>, anc ~> |0, 0, 0>, store ~> |0>
def addModM(uint[n] M, qubit[n] q, qubit[n] r, qubit[3] anc, qubit[n] store) {
  // Add, putting carry bit in anc[2]
  cc(q,r,anc[2],anc[0]);

  // Compare, anc[0] <- [M <= (a+b mod N)]
  comparator_m(M,r,anc[0],anc[1], store);

  // anc[0] <- (carry XOR [M <= (a+b mod N)]), note that carry=1 => a+b mod N < M
  // so anc[0] <- (carry OR [M <= (a+b mod N)])
  cx anc[2], anc[0];

  // Controlled subtraction
  csub(anc[0],M,r, anc[2],anc[1], store);

  // Clear the comparison bit
  ncomparator(r,q,anc[0],anc[1]);
}

@pre M > 1, q ~> |a:uint[n]{a < M}>, r ~> |b:uint[n]{b < M}>, anc ~> |0, 0, 0>, store ~> |0>
@post q ~> |a>, r ~> |(b - a + M) % M>, anc ~> |0, 0, 0>, store ~> |0>
def subModM(uint[n] M, qubit[n] q, qubit[n] r, qubit[3] anc, qubit[n] store) {
  // Clear the comparison bit
  ncomparator(r,q,anc[0],anc[1]);

  // Controlled subtraction
  cadd(anc[0],M,r, anc[2],anc[1], store);

  // anc[0] <- (carry XOR [M <= (a+b mod N)]), note that carry=1 => a+b mod N < M
  // so anc[0] <- (carry OR [M <= (a+b mod N)])
  cx anc[2], anc[0];

  // Compare, anc[0] <- [M <= (a+b mod N)]
  comparator_m(M,r,anc[0],anc[1], store);

  // Add, putting carry bit in anc[2]
  ccinv(q,r,anc[2],anc[0]);
}

@pre M > 1, q ~> |a:uint[n]{a < M}>, r ~> |b:uint[n]{b < M}>, anc ~> |0, 0, 0>, store ~> |0>
@post q ~> |a>, r ~> |b>, anc ~> |0, 0, 0>, store ~> |0>
def checkAddSubModM(uint[n] M, qubit[n] q, qubit[n] r, qubit[3] anc, qubit[n] store) {
  addModM(M, q, r, anc, store);
  subModM(M, q, r, anc, store);
}

@pre M > 1, r ~> |b:uint[n]{b < M}>, carry ~> |0>, cmp ~> |0>, anc ~> |0>, store ~> |0>
@post r ~> |(2*b) % M>, carry ~> |0>, cmp ~> |(M <= 2*b)>, anc ~> |0>, store ~> |0>
def shift(uint[n] M, qubit[n] r, qubit carry, qubit cmp, qubit anc, qubit[n] store) {
  swap r[n-1], carry;
  for uint i in [1:n-1] {
    swap r[n-i], r[n-i-1];
  }
  comparator_m(M,r,cmp,anc, store);
  cx carry, cmp;
  csub(cmp,M,r, carry,anc, store);
}

def unshift(uint[n] M, qubit[n] r, qubit carry, qubit cmp, qubit anc, qubit[n] store) {
  cadd(cmp, M, r, carry, anc, store);
  cx carry, cmp;
  comparator_m(M,r,cmp,anc, store);
  for uint i in [1:n-1] {
    swap r[i], r[i-1];
  }
  swap r[n-1], carry;
}

@pre M > 1, r ~> |b:uint[n]{b < M}>, carry ~> |0>, cmp ~> |0>, anc ~> |0>, store ~> |0>
@post r ~> |b>, carry ~> |0>, cmp ~> |0>, anc ~> |0>, store ~> |0>
def checkUnshift(uint[n] M, qubit[n] r, qubit carry, qubit cmp, qubit anc, qubit[n] store) {
  shift(M, r, carry, cmp, anc, store);
  unshift(M, r, carry, cmp, anc, store);
}

def gcd(uint[n] a, uint[n] b) -> uint[n] {
  uint[n] ret = 0;
  uint[n] flag = 0;
  uint[n] aa = 0;
  uint[n] bb = 0;
  aa = a;
  bb = b;
  for uint i in [0:3*n] {
    if (flag == 0) {
      if (aa > bb) { aa = aa % bb; } else { bb = bb % aa; }
      if (aa == 0) { ret = bb; flag = 1; }
      if (bb == 0) { ret = aa; flag = 1; }
    }
  }
  return ret;
}

def minv(uint[n] M, uint[n] a) -> uint[n] {
  uint[n] ret = 1;
  for uint i in [1:2**n]{
    if (i < M && ((a * i) % M) == 1){
      ret = i;
    }
  }
  return ret;
}

@pre gcd(a, M) == 1, a > 0, a < M
@post ret ~> 1
def checkInv(uint[n] M, uint[n] a) -> uint[n] {
  return (a * minv(M, a)) % M;
}

def order(uint[n] M, uint[n] a) -> uint[n] {
  uint[n] current = 1;
  uint[n] ret = 0;
  uint[n] flag = 0;
  for uint i in [1:(2**n)-1] {
    current = (current * a) % M;
    if (i < M && current == 1 && flag == 0) {
      ret = uint[n](i);
      flag = 1;
    }
  }
  return ret;
}

@pre M > 1, gcd(a, M) == 1, a > 1
@post ret ~> 1
def checkOrd(uint[n] M, uint[n] a) -> uint[n] {
  uint[n] period = order(M, a);
  uint[n] result = 1;
  for uint i in [1:2**n-1] {
    if (uint[n](i) <= period) {
      result = (result * a) % M;
    }
  }
  return result;
}

@pre M > 1, q ~> |b:uint[n] { b < M }>, r ~> |0>, carry ~> |0>, cmps ~> |0>, anc ~> |0>, store ~> |0>
@post q ~> |b>, r ~> |(a*b) % M>, carry ~> |0>, cmps ~> |0>, anc ~> |0>, store ~> |0>
def constOopMult(uint[n] M, uint[n] a, qubit[n] q, qubit[n] r, qubit carry, qubit[n] cmps, qubit[3] anc, qubit[n] store) {
  for uint j in [0:n-1] {
    if (a[j] == 1) {
      addModM(M, q, r, anc, store);
    }
    shift(M, q, carry, cmps[j], anc[0], store);
  }

  for uint k in [1:n] {
    unshift(M, q, carry, cmps[n-k], anc[0], store);
  }
}

@pre M > 1, q ~> |b:uint[n] { b < M }>, r ~> |(a*b) % M>, carry ~> |0>, cmps ~> |0>, anc ~> |0>, store ~> |0>
@post q ~> |b>, r ~> |0>, carry ~> |0>, cmps ~> |0>, anc ~> |0>, store ~> |0>
def constUnMult(uint[n] M, uint[n] a, qubit[n] q, qubit[n] r, qubit carry, qubit[n] cmps, qubit[3] anc, qubit[n] store) {
  for uint k in [1:n] {
    shift(M, q, carry, cmps[k-1], anc[0], store);
  }

  for uint j in [0:n-1] {
    unshift(M, q, carry, cmps[n-1-j], anc[0], store);
    if (a[n-1-j] == 1) {
      subModM(M, q, r, anc, store);
    }
  }

}

@pre q ~> |a:uint[n]>, r ~> |b:uint[n]>
@post q ~> |b>, r ~> |a>
def SWAP(qubit[n] q, qubit[n] r) {
  for uint i in [0:n-1] { swap q[i], r[i]; }
}

@pre M > 1, (gcd(a, M) == 1) && (a < M), q ~> |b:uint[n] { b < M }>, r ~> |0>, carry ~> |0>, cmps ~> |0>, anc ~> |0>, store ~> |0>
@post q ~> |(a*b) % M>, r ~> |0>, carry ~> |0>, cmps ~> |0>, anc ~> |0>, store ~> |0>
def inPlaceMult(uint[n] M, uint[n] a, qubit[n] q, qubit[n] r, qubit carry, qubit[n] cmps, qubit[3] anc, qubit[n] store) {
  constOopMult(M, a, q, r, carry, cmps, anc, store);
  SWAP(q, r);
  constUnMult(M, minv(M, a), q, r, carry, cmps, anc, store);
}

@pre M > 1, (gcd(a, M) == 1) && (a < M), ctl ~> |c:bit>, q ~> |b:uint[n] { b < M }>, dummy ~> |0>, work ~> |0>, cmps ~> |0>, anc ~> |0>, carry ~> |0>, store ~> |0>
@post ctl ~> |c>, q ~> |c*((b*a) % M) + (~c)*b>, dummy ~> |0>, work ~> |0>, cmps ~> |0>, anc ~> |0>, carry ~> |0>, store ~> |0>
def cMult(uint[n] M, uint[n] a, qubit ctl, qubit[n] q, qubit[n] dummy, qubit[n] work, qubit[n] cmps, qubit[3] anc, qubit carry, qubit[n] store) {
  x ctl;
  cSWAP(ctl, q, dummy);
  inPlaceMult(M, a, q, work, carry, cmps, anc, store);
  cSWAP(ctl, q, dummy);
  x ctl;
}

@pre M > 1, gcd(a, M) == 1, a < M, q ~> |b:uint[n]>, r ~> |0>, dummy ~> |0>, work ~> |0>, cmps ~> |0>, anc ~> |0>, carry ~> |0>, store ~> |0>
@post q ~> |b>, r ~> |(a^b) % M>, dummy ~> |0>, work ~> |0>, cmps ~> |0>, anc ~> |0>, carry ~> |0>, store ~> |0>
def modExp(uint[n] M, uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit[n] cmps, qubit[3] anc, qubit carry, qubit[n] store) {
  // Keep the input base unchanged for the postcondition.
  uint[n] power = a;
  x r[0];
  for int i in [0:n-1] {
    cMult(M, power, q[i], r, dummy, work, cmps, anc, carry, store);
    power = (power * power) % M;
  }
}

@pre q ~> |x:uint[n]>
@post q ~> sum{y:uint[n]}.exp(-2*x*y/(2^n))|y>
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

@pre M > 1, (gcd(a, M) == 1) && (a < M), q ~> |0>, r ~> |0>, dummy ~> |0>, work ~> |0>, cmps ~> |0>, anc ~> |0>, carry ~> |0>, store ~> |0>
@post (q, r) ~> sum{b:uint[n]}.sum{c:uint[n]}.exp(-2*b*c/(2^n))|c, (a^b) % M>
def shor(uint[n] M, uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit[n] cmps, qubit[3] anc, qubit carry, qubit[n] store) {
  h q;
  modExp(M, a, q, r, dummy, work, cmps, anc, carry, store);
  iqft(q);
}

@pre M > 1, (gcd(a, M) == 1) && (a < M) && ((2^n % order(M, a)) == 0), q ~> |0>, r ~> |0>, dummy ~> |0>, work ~> |0>, cmps ~> |0>, anc ~> |0>, carry ~> |0>, store ~> |0>
@post ret ~> 0
def checkShor(uint[n] M, uint[n] a, qubit[n] q, qubit[n] r, qubit[n] dummy, qubit[n] work, qubit[n] cmps, qubit[3] anc, qubit carry, qubit[n] store) -> uint[n] {
  shor(M,a,q,r,dummy,work,cmps,anc,carry,store);

  uint[n] residue = measure r;
  uint[n] sample = measure q;

  return sample % (2**n / order(M, a));
}
