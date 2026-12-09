OPENQASM 3.0;

@pre  ctrls ~> |a:bit,b:bit>, tgt ~> |c:bit>
@post ctrls ~> |a,b>,         tgt ~> |c + a*b>
def toffoli(qubit[2] ctrls, qubit tgt) {
  ccx ctrls[0],ctrls[1],tgt;
}
