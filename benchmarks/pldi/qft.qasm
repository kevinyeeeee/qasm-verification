OPENQASM 3.0;
const uint n = 32;
@pre q ~> |qval:uint[n]>
@post q ~> sum{rval:uint[n]}.exp(2*qval*rval/(2^n))|rval>
def qftn(qubit[n] q) {
    for int i in [0:(n/2)-1] {
      swap q[i], q[n-1-i];
    }
    for int i in [0:n-1] {
        h q[i];
        for int j in [i+1:n-1] {
            cp(2*pi/(2**(j-i+1))) q[i], q[j];
        }
    }
}
