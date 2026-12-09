OPENQASM 3.0;

include "stdgates.inc";

const uint n = 1000;

@pre q ~> |e:bit>, anc ~> |0>, r ~> |0>
@post r ~> |e>, anc ~> |0>, q ~> |0>
def tele(qubit q, qubit anc, qubit r) {
  h anc;
  cx anc,r;

  cx q, anc;
  h q;
  bit[2] result;
  result[0] = measure q;
  result[1] = measure anc;
  if (result[1] == 1) { x r; }
  if (result[0] == 1) { z r; }

  reset q;
  reset anc;
}

@pre q ~> |e:uint[n]>, r ~> |0>, w ~> |0>
@post w ~> |e>, r ~> |0>, q ~> |0>
def teleTest(qubit[n] q, qubit[n] r, qubit[n] w) {
  for uint i in [0:n-1] {
    tele(q[i], r[i], w[i]);
  }
}
    
