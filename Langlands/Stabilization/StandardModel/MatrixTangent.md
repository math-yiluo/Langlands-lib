# Polynomial tangent calculations for a matrix group

`Tangent.slope V p` reads the coefficient of $t$ in $p(1+tV)$.
This internal construction implements first derivatives for the tangent
space in `SigmaStatement`, needed to compute the positive roots in
Arthur, *The Endoscopic Classification of Representations*, §4.1,
p. 167, (4.1.5), and §4.5, p. 209, and Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5,
§5.7, p. 135, (5.7.15).

Polynomial induction gives the chain rule in the following form. If two
polynomial paths start at the same point and their degree-one coefficients
are proportional with a common scalar, the same proportionality holds
after any polynomial substitution. The multiplication step uses the
constant and degree-one coefficients of a product.

For a tangent vector, two functions agreeing on the group have equal
derivatives, by applying the defining equations to their difference.
Conversely `of_path` constructs a tangent vector from the first coefficient
of a polynomial path through the identity in the group. Indeed a vanishing
equation restricted to this path is zero on all complex numbers and hence
is the zero polynomial. Finally `slope_conjugate` evaluates the derivative
of a polynomial after conjugation by a fixed matrix $s$. On a vector
satisfying $sV=cVs$ it is $c$ times the original derivative, by the same
substitution rule applied to the entries of $s(1+tV)s^{-1}$.
