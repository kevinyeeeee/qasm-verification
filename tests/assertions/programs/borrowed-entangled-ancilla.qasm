OPENQASM 3.0;
// A borrowed dirty qubit must retain its state AND its reference entanglement.
// Two rounds cancel the unknown borrowed bit while computing a*b into target.
qubit[2] data;
qubit borrowed;
qubit reference;
qubit target;
reset data;
reset borrowed;
reset reference;
reset target;
h data[0];
h data[1];
h borrowed;
cx borrowed, reference;
ccx data[0], borrowed, target;
cx data[1], borrowed;
ccx data[0], borrowed, target;
cx data[1], borrowed;
// expect-assert true borrowed-state-and-entanglement-restored
@assert (data,target) ~> sum{a:bit,b:bit}.|a,b,a*b>, (borrowed,reference) ~> sum{d:bit}.|d,d>
barrier;
// expect-assert false dirty-does-not-mean-zero
@assert borrowed ~> |0>
barrier;
