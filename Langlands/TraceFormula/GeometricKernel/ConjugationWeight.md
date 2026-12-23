# The compact-coordinate conjugation weight

For a based action, a set \(J\) of simple-root orbits, an adelic
translation \(z\), and a compact coordinate \(k\), the function
`conjugationWeight` is

\[
  \int_{Y_J} \Gamma_J^G(v_J(s_J(y)),-H_0(kz))\,dy.
\]

Here \(Y_J\) has one real coordinate per orbit outside \(J\),
\(s_J\) is `splitSection` and \(v_J\) is `splitHeight`. The integrand is
`orbitGamma`, valued in the complex numbers via the integer cast.
`orbitVolume` is product Lebesgue measure in the orbit means of the
fundamental weights. It is sigma-finite additive Haar measure. This fixes
the measure in the conjugation weight of Labesse and Waldspurger,
*La formule des traces tordue d'après le Friday Morning Seminar*, section
“Action de la conjugaison”, definition of \(u_{\tilde Q}(k,y)\). Comparing
this choice with a different Haar measure requires the corresponding
change of normalization.

`measurable_orbitGamma` uses continuity of the linear section.
`orbitGamma_support` applies `splitGamma_projected_bound` in every
coordinate and uses the right inverse identity. One compact box suffices
for all \(k\) and for \(z\) in any prescribed compact set. Its indicator
majorizes the integrand in absolute value. This gives absolute
integrability for each \(k,z\), measurability of the weight in \(k\),
uniform boundedness for these translations, and integrability in \(k\)
for every finite measure.

`integral_splitGamma` applies `splitGamma_equiv` and translation
invariance of the orbit volume. Integrating along the fixed section at
any complementary coordinate and any truncation parameter gives exactly
the same weight. At the top index the coordinate space has dimension
zero and the measure is unit point mass, so the weight is one. For a
translation in the compact subgroup the displacement vanishes. The
Gamma matrix is then the identity, giving weight zero for every proper
index.
