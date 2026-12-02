// An example meant to show the ability to perform local reasoning in
// an entangled context. Notably, invoking teleport uses a type of frame rule
// which is inadmissible in typical quantum separation logics, where the
// separating conjunction asserts separability of states.
//
// It's an interesting example because without some notion of basis locality,
// this fairly trivial property is challenging to express. In particular, the
// obvious specification for teleport would have the form
//          {t == |psi> && ...} teleport {b == |psi>}
// but this obviously can't be applied in the entanglement swapping case below,
// as a & b are not separable. The basis-independent entanglement-modular
// specification of teleport is hence
//          { |psi> } teleport { (I_{frame} \otimes teleport_{t,a,b})|psi> }
// where |psi> is the state of the entire memory, but obviously this tells us
// nothing useful about teleport.
//
// On a side note, it also gives an example where:
//   1. we want a post condition that doesn't describe all qubits, and
//   2. initializing qubits in |0> rather than resetting

include "stdgates.inc";


@pre (q, r) ~> |0, 0>
@post (q, r) ~> sum{qval:bit}.|qval, qval>
def bellPrep(qubit q, qubit r) {
  h q;
  cx q,r;
}

@pre q ~> |qval:bit>, (anc, r) ~> sum{qval:bit}.|qval, qval>
@post r ~> |qval>, discard (q, anc)
def teleport(qubit q, qubit anc, qubit r) {
  bit[2] result;

  // Bell measurement
  cx q,anc;
  h q;
  measure q -> result[0];
  measure anc -> result[1];

  // Classical correction
  if (result[0] == 1) { z r; }
  if (result[1] == 1) { x r; }
}

@pre (q, anc[0]) ~> sum{qval:bit}.|qval, qval>, (anc[1], r) ~> sum{qval:bit}.|qval, qval>
@post (q, r) ~> sum{qval:bit}.|qval, qval>, discard (anc[0], anc[1])
def distributeBell(qubit q, qubit[2] anc, qubit r) {

  // Teleport anc[0] to r
  teleport(anc[0],anc[1],r);

}
