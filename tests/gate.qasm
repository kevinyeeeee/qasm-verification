OPENQASM 3.0;

@pre a == |y> 
@post a == x|y>
def myX(qubit a) {
  x a;
}
