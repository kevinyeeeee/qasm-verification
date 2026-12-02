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
