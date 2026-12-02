include "stdgates.inc";

@pre anc ~> |0>, q ~> |qval:bit>
@post anc ~> |0>, q ~> exp(qval/4)|qval>
def t_gate_teleportation (qubit anc, qubit q) {
    //prepare T-state
    h anc;
    t anc;

    //entangle
    cx q, anc;

    //conditional S correction on q
    bit result = measure anc;
    if ( result == 1 ){
        x anc;
        s q;
    }
}

