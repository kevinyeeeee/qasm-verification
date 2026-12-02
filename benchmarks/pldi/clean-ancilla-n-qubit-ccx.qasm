include "stdgates.inc";

const uint n = 9;

def AND(uint[n] value)-> bool {
    bool result = 1;
    for int i in [0:n-1] { result = result * value[i]; }
    return result;
}

@pre ctl ~> |controls:uint[n]>, target ~> |value:bit>, anc ~> |0>
@post ctl ~> |controls>, target ~> |value+AND(controls)>, anc ~> |0>
def clean_ancilla_n_qubit_ccx (qubit[n] ctl, qubit target, qubit anc) {
    //Step-1
    ccx ctl[0], ctl[1], anc;
    for uint i in [1:n/2-1] { ccx ctl[2*i+1], ctl[2*i], ctl[2*i-1]; }
    for uint i in [0:n-4]   { x ctl[i]; }
    //Step-2
    ccx ctl[n-1], ctl[n-4], ctl[n-5];
    for uint i in [3:n/2] { ccx ctl[n-2*i+1], ctl[n-2*i], ctl[n-2*i-1]; }
    //Step-3
    ccx anc, ctl[0], target;
    //Step-4
    for uint i in [0:n/2-3] { ccx ctl[2*i+2], ctl[2*i+1], ctl[2*i]; }
    ccx ctl[8], ctl[5], ctl[4];
    for uint i in [0:n-4]   { x ctl[i]; }
    for uint i in [1:n/2-1] { ccx ctl[n-2*i], ctl[n-2*i-1], ctl[n-2*i-2]; }
    ccx ctl[0], ctl[1], anc;
}
