# Convergence and relative rank zero for the local geometric weight

`Langlands.TraceFormula.Local.SemisimpleJStatement` concerns
`ParabolicHeights.semisimpleJ` in `Equisingular`. Take a nonarchimedean
local field of characteristic zero, a finite family of parabolic height
charts as there, and a semisimple model at the image \(\delta\) of a
rational Levi point. Assume `Equisingular`, so that the rational points
\(H\) of the neutral centralizer lie in the Levi. Write \(Z\) for the full
rational twisted centralizer. Fix an additive Haar measure on the
finite-dimensional real space \(V\) of projected heights, an ambient Haar
measure and an `OrbitMeasure` \(m\) for \(H\). Take a multiplicative
character \(\omega\) with continuous complex values. Unitarity is unnecessary.

For each Schwartz–Bruhat function \(f\) the density, including the volume of
the convex hull, is integrable for \(m.\nu\) on \(H\backslash G(F)\).
The resulting \(J\) is complex linear in \(f\) and vanishes identically
if \(\omega\) is nontrivial on \(H\).

## Comparisons

Suppose \(V\) is a singleton of mass one. Write \(d\) for
`sqrtDiscriminant` at \(\delta\). Then

* \(J(f)=d\,O_H^\omega(f)\), where \(O_H^\omega\) is `orbital` with
  the neutral quotient measure and character.
* For \(\omega=1\), \(J(f)\) equals \(d\) times
  `TraceFormula.twistedOrbitalIntegral` for any monoid endomorphism
  agreeing pointwise with the rational twist and any inclusion of \(H\)
  in its twisted centralizer at \(\delta\). The measure in this formula
  is the pushforward of \(m.\nu\) by `leftQuotientProjection`. This includes
  the identity endomorphism in the ordinary case.
* If each element of \(Z\) commutes with every element of \(H\), and \(n\)
  is an `OrbitMeasure` for \(Z\) with the same ambient measure and
  `Components` data for \(H\le Z,m,n\), then
  \([Z:H]^{-1}J(f)=d\,O_Z^\omega(f)\) with quotient measure \(n.\nu\).
  Here `componentIndex` counts rational cosets. The `Components` hypothesis
  relates the Haar measures by counting these cosets. The preceding
  pushforward formula needs no such compatibility with a second measure.

## Mathematical origin

This is an internal consequence proposed for the integral in `Equisingular`
and the orbit theory in `Endoscopy.SimultaneousTransfer`. The common open
compact subgroup preserves each height by right translation, since only
the final compact factor changes in the height formula. Thus the volume
is locally constant. The intended convergence argument combines
`semisimpleOrbitProper` and `orbitIntegrable` with the compact support of
\(f\). The character and hull volume need only be controlled on the
resulting compact subset of the quotient. Linearity uses the linear
weighted restriction and integrability, and the zero convention is built
into that restriction. In dimension zero the hull is nonempty because
there is a distinguished chart. Its volume is one, leaving the change
of quotient by pushforward or by `centralizerIndex`. These comparisons
retain the discriminant factor in \(J\).
