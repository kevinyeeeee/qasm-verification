// Implements the Section 5.2 / Figure 3 construction from
// Khattar–Gidney (arXiv:2407.17966): the 2n−3 Toffoli, O(n)-depth
// n-bit Toffoli using one clean ancilla.
include "stdgates.inc";

const uint n = 8;

def AND(bit[n] value)->bit {
    bit result=1;
    for int i in [0:n-1] { result = result * value[i]; }
    return result;
}

@pre ctl ~> |controls:bit[n]>, target ~> |value:bit>, anc ~> |0>, n>=5
@post ctl ~> |controls>, target ~> |value+AND(controls)>, anc ~> |0>
def clean_ancilla_n_qubit_toffoli (qubit[n] ctl, qubit target, qubit anc) {
    if (n%2 == 0) {
        //Step-1
        ccx ctl[0], ctl[1], anc;
        for uint i in [1:n/2-1] { ccx ctl[2*i+1], ctl[2*i], ctl[2*i-1]; }
        for uint i in [0:n-5]   { x ctl[i]; }
        x ctl[n-3];
        //Step-2
        ccx ctl[n-3], ctl[n-5], ctl[n-6];
        for uint i in [4:n/2] { ccx ctl[n-2*i+2], ctl[n-2*i+1], ctl[n-2*i]; }
        // //Step-3
        ccx anc, ctl[0], target;
        // //Step-4
        for uint i in [4:n/2] { ccx ctl[2*i-6], ctl[2*i-7], ctl[2*i-8]; }
        ccx ctl[n-3], ctl[n-5], ctl[n-6];
        for uint i in [0:n-5]   { x ctl[i]; }
        x ctl[n-3];
        for uint i in [1:n/2-1] { ccx ctl[n-2*i+1], ctl[n-2*i], ctl[n-2*i-1]; }
        ccx ctl[0], ctl[1], anc;
    }
    if (n%2 == 1){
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
        ccx ctl[n-1], ctl[n-4], ctl[n-5];
        for uint i in [0:n-4]   { x ctl[i]; }
        for uint i in [1:n/2-1] { ccx ctl[n-2*i], ctl[n-2*i-1], ctl[n-2*i-2]; }
        ccx ctl[0], ctl[1], anc;
    }
}
