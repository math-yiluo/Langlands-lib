# Field data for real descent

`finiteDimensional_closure` and `real_data` use a real algebra isomorphism
from the chosen algebraic closure of the reals to the complex numbers.
Transporting complex conjugation across this isomorphism gives a nonidentity
involution. Classification of real algebra maps from the complex numbers
to themselves shows that this is the only nonidentity element of the
Galois group.

Algebraic closedness gives a fourth root $a$ of $-1$. Its squared complex
norm is nonnegative and has fourth power $1$, so it is $1$. Transporting
this equality back to the algebraic closure gives $\sigma(a)a=1$. This is
the scalar required to normalize the change of unitary form to determinant
one in `SpecialPrenormRealizationStatement`.
