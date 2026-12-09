include "stdgates.inc";

qubit[5] a;
qubit[5] b;
qubit c;

reset a;

t a[0];
t a;
cx a, b;
ccx a, c, b;

measure b;
