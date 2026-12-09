include "stdgates.inc";

const int n = 16;

def add(qubit[n] a, qubit[2*n] b) {
  for int i in [0:n-1] {
    x a[i];
  }
}
