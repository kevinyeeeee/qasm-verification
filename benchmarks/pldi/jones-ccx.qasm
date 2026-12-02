include "stdgates.inc";

@pre q ~> |qval:bit>, r ~> |rval:bit>, target ~> |tval:bit>, anc ~> |0>
@post q ~> |qval>, r ~> exp(-(qval*rval)/2)|rval>, target ~> |tval+qval*rval>, anc ~> |0>
gate cj_tof_star q, r, target, anc {
    h target;
    cx q, anc;
    cx target, q;
    cx target, r;
    cx r, anc;
    tdg q;
    tdg r;
    t target;
    t anc;
    cx r, anc;
    cx target, r;
    cx target, q;
    cx q, anc;
    h target;
}

@pre q ~> |qval:bit>, r ~> |rval:bit>, target ~> |tval:bit>, anc1 ~> |0>, anc2 ~> |0>
@post q ~> |qval>, r ~> |rval>, target ~> |tval + qval*rval>, anc1 ~> |0>, anc2 ~> |0>
def cj_tof (qubit q, qubit r, qubit target, qubit anc1, qubit anc2) {
    cj_tof_star q, r, anc1, anc2;
    s anc1;
    cx anc1, target;
    h anc1;
    bit result = measure anc1;
    if (result == 1){
        cz q, r;
        x anc1;
    }
}
