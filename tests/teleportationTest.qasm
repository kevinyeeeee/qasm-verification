OPENQASM 3.0;

include "stdgates.inc";

const uint n = 1000;

@pre q ~> |e:bit>, (anc, r) ~> sum{qval:bit}.|qval, qval>
@post r ~> |e>
def tele(qubit q, qubit anc, qubit r) {
  cx q, anc;
  h q;
  bit[2] result;
  result[0] = measure q;
  result[1] = measure anc;
  if (result[1] == 1) { x r; }
  if (result[0] == 1) { z r; }
}

@pre q ~> |e:uint[n]>, (r,w) ~> sum{qval:uint[n]}.|qval,qval>
@post w ~> |e>
def teleTest(qubit[n] q, qubit[n] r, qubit[n] w) {
  for uint i in [0:n-1] {
    tele(q[i], r[i], w[i]);
  }
}
    
