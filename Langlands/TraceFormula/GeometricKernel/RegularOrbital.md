# The strongly regular elliptic contribution

Let $s$ be a strongly regular rational twisted element in the sense of
`Endoscopy.SimultaneousTransfer.Regular`. Suppose its coarse class is an
elliptic selection for the given truncation datum and based action. Write
$H$ for the norm-one adelic group, $C$ for the full twisted centralizer of
$s$ in $H$, and $\Lambda$ for its rational stabilizer. Take a continuous
unitary character $\omega$ trivial on the rational points and the canonical
split subgroup.

`Data.regular_measures` obtains compatible measures from properness of the
orbit map. For **any** such choice, `Data.regular_elliptic_term` proves
finiteness of the rational covolume, integrability of the orbital function,
and the formula at every truncation parameter $t$

\[
 J^t_{[s]}(f) = \operatorname{vol}(\Lambda\backslash C)
   \int_{C\backslash H} F_s(x)\,d\dot x.
\]

When $\omega|_C=1$, the function $F_s$ is the descent of
$\omega(x)\bar f(x^{-1}s\theta(x))$, where $\bar f$ denotes the central
average. Otherwise it vanishes by `ellipticOrbitalFunction_mk`.

The internal construction `regularRepresentative` adds the principal point
of $s$ to the compact set bounding the support. This makes the same single
representative active even if the test vanishes on the orbit. Coverage
follows from `regularClass_eq_twistedClass`. The proof unfolds the finite
orbit sum with that representative and applies
`rationalOrbitIntegral_eq_orbital` to the resulting integral.

For every elliptic selection allowed in the geometric kernel,
`Data.integralFunctional_conjugation_elliptic` proves that the pullback
$f^z(g)=f(zg\theta(z)^{-1})$ multiplies the contribution by $\omega(z)$
for any adelic $z$. It uses right invariance of the canonical quotient
measure and translates the centrally averaged rational sum.
`Data.regular_elliptic_conjugation` transports this identity to the single
orbital term by evaluating the formula at zero.
