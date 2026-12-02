@pre q ~> |qval:bit>, r ~> |rval:bit>, target ~> |0> + exp(1/4)|1>
@post q ~> |qval>, r ~> |rval>, target ~> |qval*rval>
gate and q, r, target {
    cx q, target;
    cx r, target;
    cx target, q;
    cx target, r;
    tdg q;
    tdg r;
    t target;
    cx target, q;
    cx target, r;
    h target;
    s target;
}

@pre q ~> |qval:bit>, r ~> |rval:bit>, target ~> |qval*rval>
@post q ~> |qval>, r ~> |rval>, target ~> |0>
def cg_tof_2 (qubit q, qubit r, qubit target) {
    h target;
    bit result = measure target;
    if (result == 1){
        cz q, r;
        x target;
    }
}
