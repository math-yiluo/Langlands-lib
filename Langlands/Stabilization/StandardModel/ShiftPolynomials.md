# Polynomial factors for the shift

`ShiftPolynomials.of_gen` and `gen` characterize the generalized
eigenspace for a nonzero scalar $a$ on complex sequences with shift
$Sf(n)=f(n+1)$. Its elements are precisely $a^n p(n)$ for complex
polynomials $p$.

To extract $p$, induct on a power of $S-a$ killing the sequence.
After removing $a^n$, the induction step takes a discrete primitive
of the previous sequence divided by $a$. The span of the binomial
sequences $\binom nk$ admits such primitives by Pascal's identity.
The initial value supplies the integration constant. Falling
factorials express these sequences by polynomials.

Conversely multiplication by the index preserves the generalized
eigenspace. Apply $S-a$ to $n f(n)$ and induct on the exponent
killing $f$. Polynomial induction then gives the converse for every
polynomial. These statements are used to interpolate matrix powers.
