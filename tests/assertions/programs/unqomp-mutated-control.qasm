OPENQASM 3.0;
// Naively appending the inverse to Unqomp's input circuit uses the NEW x.
// The asymmetric input y=0 keeps the arithmetic result observable.
qubit xreg;
qubit yreg;
qubit carryin;
qubit tmp;
reset xreg;
reset yreg;
reset carryin;
reset tmp;
h xreg;
h carryin;
ccx carryin, xreg, tmp;
cx carryin, xreg;
cx tmp, yreg;
ccx carryin, xreg, tmp;
// expect-assert false mutated-control-leaves-carry-garbage
@assert tmp ~> |0>
barrier;
// The leftover tmp is carryin, not the original carry a*c.
// expect-assert true exact-broken-adder-state
@assert (xreg,yreg,carryin,tmp) ~> sum{a:bit,c:bit}.|a+c,a*c,c,c>
barrier;
