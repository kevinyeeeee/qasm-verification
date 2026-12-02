OPENQASM 3.0;

def pc(uint[3] value) -> uint[2] {
    uint[2] count = 0;
    if (value[0] == 1) { count += 1; }
    if (value[1] == 1) { count += 1; }
    if (value[2] == 1) { count += 1; }
    return count;
}

// also works with user defined pc in place of popcount
@pre popcount(errors) <= 1, anc ~> |0, 0>, q ~> |a:bit, a, a>
@post q ~> |a, a, a >
def err(qubit[3] q, qubit[2] anc, bit[3] errors) {
    for int i in [0:2] {
        if (errors[i] == 1) { x q[i]; }
    }

    cx q[0], anc[0];
    cx q[1], anc[0];
    cx q[1], anc[1];
    cx q[2], anc[1];

    uint[2] syndrome = 0;
    syndrome = measure anc;

    if (syndrome == 1) { x q[0]; }
    if (syndrome == 2) { x q[2]; }
    if (syndrome == 3) { x q[1]; }
}
