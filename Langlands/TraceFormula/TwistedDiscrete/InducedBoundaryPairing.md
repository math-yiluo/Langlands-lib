# Continuous inducing sections on the norm-one boundary

For `X` an `InducingParabolic`, `X.boundaryRestriction` sends a function $\varphi$
on the ambient adelic group to $(m,k)\mapsto\varphi(mk)$, using the embedding
of the Levi through the parabolic. Here $m$ ranges over the norm-one adelic
Levi and $k$ over the chosen compact subgroup. The product measure uses Haar
measure on a fundamental domain for the rational Levi points in the first
factor and Haar probability in the second. This is the order of variables in
`StandardParabolicFamily.leviCompactMeasure`.

`X.exists_boundaryPairing` compares this restriction with the weighted model
of normalized induction. If $x,z$ have continuous sections $\varphi,\psi$ and
$b,c$ are $L^2$ classes representing their boundary restrictions, then

$$
\langle x,z\rangle=C\langle b,c\rangle
$$

with a single $C>0$ depending only on the induction data. No compact finiteness
of these sections is required. The assertion assumes the indicated boundary
classes exist.

This is a consequence of the weighted pairing formula
`exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct`. The inner
product in the induced Hilbert space is conjugate linear in its first entry,
so the two functions enter the induced integral in reverse order. The
boundary integrand is integrable by the $L^2$ pairing estimate. Fubini puts
$k$ on the outside. For each $k$, continuity and invariance under the rational
Levi allow `integral_discreteQuotientMeasure_out` to replace the fundamental
domain integral by the integral over the norm-one rational quotient. This
gives precisely the norm-one pairing in the weighted formula.
