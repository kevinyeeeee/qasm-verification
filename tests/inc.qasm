OPENQASM 3.0;

def inc(uint[2] a) -> uint[2] {
  return a+1;
}

@pre q == |i> 
@post 1 == |inc(i)>
def increment(qubit[2] q) {
  cx q[0],q[1];
  x q[0];
}
