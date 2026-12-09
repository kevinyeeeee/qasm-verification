include "stdgates.inc";

@unitary |a:bit> --> |a+1>
gate myX q {
  x q;
}
