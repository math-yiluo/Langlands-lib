# Convergence and relative rank zero for the local geometric weight: proof

The module `Langlands.TraceFormula.Local.SemisimpleJ` proves
`Langlands.TraceFormula.Local.SemisimpleJStatement` as the theorem
`Langlands.TraceFormula.Local.semisimpleJ`, and deduces the corollary
`Langlands.TraceFormula.Local.fullSemisimpleJ_eq_orbital` for the whole group
as its own Levi (`FullLevi`). Notation is as in `SemisimpleJStatement`:
\(D\) is a family of parabolic height charts with distinguished chart
`D.base`, \(\delta\) is the image `D.point p` of a rational Levi point,
\(H\) is the group of rational points of the neutral centralizer of the
semisimple model \(S\), \(m\) is an `OrbitMeasure` for \(H\), \(\omega\) is a
character with continuous complex values and \(f\) is a Schwartz–Bruhat
function on \(G(F)\).

## General facts on twisted orbits

Three private lemmas unfold `weightedOrbit` for a twisted space \(B\) and a
subgroup \(H\le Z_B(\delta)\):

* if \(H\le\ker\omega\), then on the coset of \(x\) the weighted orbit
  function is \(\omega(x)\,f(x^{-1}\cdot\delta)\);
* if \(H\not\le\ker\omega\), it is identically zero;
* where it is nonzero, the orbit point of the coset lies in the topological
  support of \(f\).

A fourth private lemma shows that \(x\mapsto x^{-1}\cdot\delta\) is
continuous for a topological twisted space, by composing the continuity of
the left and right actions.

## Pushforward to the twisted centralizer

`orbital_one_eq_twistedOrbitalIntegral` shows: for the trivial character,
any monoid endomorphism \(\alpha\) of \(G(F)\) agreeing pointwise with the
rational twist and any inclusion of \(H\) in its twisted centralizer at
\(\delta\), the orbital integral
\[
O^{1}_H(f)=\int_{H\backslash G(F)} f(x^{-1}\delta\,\alpha(x))\,dm.\nu(x)
\]
equals `TraceFormula.twistedOrbitalIntegral` for \(\alpha\) with the
pushforward of \(m.\nu\) by `leftQuotientProjection`. The orbit function
on the twisted centralizer quotient is continuous, since the quotient map
is open and the lifted function is \(f\) composed with the continuous orbit
map. Hence `integral_map` applies, and the two integrands agree on each coset
because \(x^{-1}\delta\,\alpha(x)\) is the rational twisted conjugate of
\(\delta\) by \(x\).

## Local constancy of the hull volume

`ParabolicHeights.height_mul_of_mem` shows that right multiplication by an
element \(k\) of the compact open subgroup of the distinguished chart leaves
every height unchanged. Indeed, all charts share this subgroup
(`sameCompact`). Writing \(g=a\,n\,c\) with `factor`, one has
\(gk=a\,n\,(ck)\) with \(ck\) in the same subgroup, and the height formula
`height_eq` depends only on the Levi factor \(a\).

`ParabolicHeights.isLocallyConstant_arthurWeight` deduces that
\(g\mapsto\) `arthurWeight` of the points \(-H_i(g)\) is locally constant:
the subgroup is open (`openCompact`), so every \(y\) near \(g\) has the form
\(gk\) with \(k\) in it, and then all heights of \(y\) and \(g\) agree.

## Integrability, linearity and vanishing

`ParabolicHeights.integrable_density` proves that the density, the weighted
orbit function times the hull volume, is \(m.\nu\)-integrable. It applies
`orbitIntegrable` to the proper orbit map supplied by `semisimpleOrbitProper`
for the reductive Levi of the distinguished chart, with the compact set
`tsupport f`. Continuity of the density follows from the first two orbit
lemmas, the continuity of \(\omega\), \(f\) and the orbit map, and the
continuity of the locally constant hull volume. The support condition is
the third orbit lemma.

`ParabolicHeights.exists_linearMap_semisimpleJ` gives the complex linear
form as `sqrtDiscriminant` times `integrateForms` applied to the linear map
\(f\mapsto\) (`weightedRestriction` of \(f\)) times the hull volume; this map
is linear because `weightedRestriction` is, and integrable by the previous
result. Its value at \(f\) is \(J(f)\) by definition.

`ParabolicHeights.semisimpleJ_eq_zero` shows that \(J\) vanishes when
\(\omega\) is nontrivial on \(H\), because the density is then zero.

## Relative rank zero

Assume that \(V\) is a subsingleton with \(dV(V)=1\).
`ParabolicHeights.orbitWeight_eq_one` shows that the hull volume is one at
every coset: the convex hull contains the point of the distinguished chart,
so it is all of \(V\), whose real measure is one. Hence the density is the
weighted orbit function and `ParabolicHeights.semisimpleJ_eq_orbital` gives
\[
J(f)=d\,O^\omega_H(f),\qquad d=\texttt{sqrtDiscriminant}\ \text{at}\ \delta .
\]
For \(\omega=1\), combining this with
`orbital_one_eq_twistedOrbitalIntegral` gives the twisted orbital integral
formula of the statement.

`ParabolicHeights.componentIndex_inv_mul_semisimpleJ` treats the full
twisted centralizer \(Z\): when each element of \(Z\) commutes with \(H\) and
`Components` data for \(H\le Z\), \(m\) and an `OrbitMeasure` \(n\) for \(Z\)
are given, `centralizerIndex` (which needs the Haar property of the ambient
measure and the continuity of \(\omega\) and \(f\)) identifies
\([Z:H]^{-1}O^\omega_H(f)\) with \(O^\omega_Z(f)\) for \(n.\nu\), and the
rank-zero formula above gives
\([Z:H]^{-1}J(f)=d\,O^\omega_Z(f)\).

The theorem `semisimpleJ` assembles these results into
`SemisimpleJStatement`.

## The whole group as its own Levi

`fullSemisimpleJ_eq_orbital` states, for the data of `fullSemisimpleJ` with
a Haar ambient measure and a continuous character,
\[
\texttt{fullSemisimpleJ}(f)=\texttt{sqrtDiscriminant}(\theta,p)\cdot
O^\omega_H(f).
\]
It applies `semisimpleJ` to `fullParabolicHeights`. There
\(V=\texttt{Fin 0}\to\mathbb R\) is a subsingleton, and its volume, the
empty product of Lebesgue measures, has total mass one
(`volume_pi`, `Measure.pi_empty_univ`). The equisingularity hypothesis holds
because the connected centralizer factors through the Levi \(G\) by its own
inclusion.

## Mathematical origin

These are internal results on the integral defined in `Equisingular`,
following the argument recorded in `SemisimpleJStatement`; the analytic input
is `semisimpleOrbitProper`, `orbitIntegrable` and `centralizerIndex` from
`Endoscopy.SimultaneousTransfer`.
