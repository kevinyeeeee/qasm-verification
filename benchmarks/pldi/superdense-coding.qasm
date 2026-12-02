@pre q ~> |0>|0> + |1>|1>
@post ret ~> message
def sd(qubit[2] q, bit[2] message) -> bit[2] {
  bit[2] result;
  if (message[1] == 1) {
    x q[0];
  }
  if (message[0] == 1) {
    z q[0];
  }
  cx q[0], q[1];
  h q[0];
  result[0] = measure q[0];
  result[1] = measure q[1];
  return result;
}
