# Characters in the matrix coordinate algebra

For a representation $\rho$ of a coordinate torus, `regular ρ` is the
space of functions on the torus given by polynomials in the entries
of $\rho$ and its inverse. It is stable under translation and inversion.
The exponents whose characters lie in this space form the integral
submodule `weights ρ`.

`LaurentImage.span` proves that every Laurent polynomial in this
space is spanned by characters from `weights ρ`. Fix an exponent $a$
of nonzero coefficient and another exponent $b$. Choose a point $x$
separating their characters and subtract $\chi_b(x)f$ from the translate
$f(x\,\cdot)$. The coefficient at $a$ stays nonzero and the term at
$b$ disappears. Induction on the finite support puts $\chi_a$ in
`regular ρ`. This gives the coordinate functions for constructing a
torus chart on the image of a regular representation.
