# Joint measurability in the split orbital integral

Write $G=\mathrm{SL}_2(F)$ and $M$ for the diagonal subgroup. To integrate
`splitDensity` from `SLTwoSplitTerm` on $M\times(G/M)^2$, one needs
measurability in all three variables together. The module derives it for
continuous complex tests on a locally compact nontrivially normed ultrametric
field, with the Borel structure on $G$ and induced measurable spaces on $M$
and $G/M$.

`splitConjugacy` sends $(\gamma,q)$ to $s(q)\gamma s(q)^{-1}$ for the chosen
representative $s(q)$. Its pullback along $M\times G\to M\times G/M$ is
$(\gamma,x)\mapsto x\gamma x^{-1}$ because the representative differs from
$x$ by right multiplication by an element of $M$, which commutes with
$\gamma$. This projection is an open quotient map, so continuity descends.
Applying the tests to the two conjugacy maps proves `continuous_orbitalDensity`.

`normalizedAbs_eq_of_norm_eq` computes the scaling factor of a nonzero
scalar on the closed unit ball. This ball has positive finite additive Haar
measure and its image is the closed ball of radius the norm of the scalar.
Thus two scalars of the same norm have equal normalized absolute value. In
an ultrametric field the spheres about zero of nonzero radius are open, so
`normalizedAbs` is continuous off zero and Borel measurable on the field.
The discriminant is polynomial in the matrix entries. Composing these maps
and multiplying by the orbital density proves `measurable_splitDensity`.
`measurable_splitDensity_mul` adds the volume weight with height measure
$\ell^{-1}$ times Lebesgue measure for $\ell>0$, using
`continuous_orbitalVolume` from `SLTwoTorusQuotient`.
