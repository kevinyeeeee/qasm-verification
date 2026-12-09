OPENQASM 3.0;
// Unqomp README's one-bit adder, with an explicit safe cleanup schedule.
// https://github.com/eth-sri/Unqomp#start-programming
// Compute carry from ORIGINAL x, use it, clear it, then change x.
qubit xreg;
qubit yreg;
qubit carryin;
qubit tmp;
reset xreg;
reset yreg;
reset carryin;
reset tmp;
h xreg;
t xreg;
h carryin;
ccx carryin, xreg, tmp;
cx tmp, yreg;
ccx carryin, xreg, tmp;
cx carryin, xreg;
// expect-assert true adder-output-and-clean-carry
@assert (xreg,yreg,carryin) ~> sum{a:bit,c:bit}.exp(a/4)|a+c,a*c,c>, tmp ~> |0>
barrier;
