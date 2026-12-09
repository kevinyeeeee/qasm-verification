include "stdgates.inc";

@pre q ~> |0> + |1>
@post q ~> |0> + |1>
def whileTest(qubit q) {
  uint[2] i;

  @assert q ~> |0> + |1>
  while (i != 0) {
    reset q;
    h q;
  }

}
