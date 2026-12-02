include "stdgates.inc";

@pre ctl ~> |controls:bit[3]>, target ~> |value:bit>, anc ~> |scratch:bit>
@post ctl ~> |controls>, target ~> |value+controls[0]*controls[1]*controls[2]>, anc ~> |scratch>
def dirty_ancilla_cccx (qubit[3] ctl, qubit target, qubit anc) {
    ccx ctl[0], ctl[1], anc;
    ccx anc, ctl[2], target;
    ccx ctl[0], ctl[1], anc;
    ccx anc, ctl[2], target;
}
