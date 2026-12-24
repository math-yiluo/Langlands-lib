# Polynomiality of the geometric integral on the full parameter space

Let $s$ be the whole set or one coarse class. Assume the automorphism
fixes the chosen pair, the based action transports the parabolic data
and the continuous character is trivial on the rational points and the
canonical split subgroup. For a test $f$ write $J_s(u)$ for `integrated`
at the truncation parameter $u$.

`integrated_polynomial` proves absolute integrability on the canonical
quotient for every $u$. The function $J_s$ is polynomial of degree at most
the number of simple-root orbits and is unchanged by adding any vector in
the common kernel of the simple roots.

## Formula and proof

For a base point $t$ where each zero-coordinate profile is integrable,
`parameterCoefficient` puts
$$
 a_J(t)=c_J\int D_J(t,0,r)\,dr
$$
with the factor and diagonal of `ParameterFiber`. The change of parameter
formula `integrated_add` is
$$
 J_s(t+X)=\sum_J a_J(t) w_J(X)
$$
for the stable standard parabolics $J$ and the displacement weights of
`DisplacementWeight`. To derive it, unfold the periodization of each
`parameterIntegrand` on the norm-one quotient. The absolute integrability
and the integral of the unfolded function follow from
`integral_parameterIntegrand`. The measure-preserving equivalence with
the canonical quotient, `quotientDiagonal_mk` and `diagonal_add` identify
the sum of these periodizations with the diagonal at $t+X$.

Finally `weightedRelative` and a step into the positive chamber provide
one such $t$. Substituting $X=u-t$ gives a finite linear combination of
polynomials by `displacementWeight_sub_mem`. Each weight is unchanged
under the indicated translations by `displacementWeight_add_central`.
The depth requirement enters only in choosing the base point.
