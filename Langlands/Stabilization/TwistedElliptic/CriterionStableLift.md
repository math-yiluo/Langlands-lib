# Changing the stable lift by a torus point

This module gives the conjugation identities used in `CriterionNormalization`
to change a factorization in Labesse's obstruction calculation (*Stable
twisted trace formula, elliptic terms*, §IV.2, pp. 513–515). The identities
follow from the test-scheme definition of `LiftedConjugation` in
`ObstructionClass`.

## Locating the stable lift

Write \(\pi_I\) for `P.stableCover`, the composite from the simply
connected stable cover \(C_I\) into the enlarged group \(H\).
`stableCover_factor` factors it through the stable model and hence
`stableCover_mem` places its image in the enlarged stable group \(I_1\).
`stableCover_torus` instead uses the maps of tori in the resolution. It
gives the composite on \(S_{\rm sc}\) through \(T_{\rm sc}, T, T_1\).

Suppose \(c\) is a point of the stable torus \(S_1\) and \(k\) is a lift
on the test scheme in the sense that \(c\pi_I(k)^{-1}\) centralizes
\(I_1\). This error centralizes the image of \(S_{\rm sc}\). So does
\(c\), since both lie in \(T_1\). Thus \(\pi_I(k)\) centralizes the
image of \(S_{\rm sc}\) on all refinements of the test.

`stableCover_torus_centralizer` pulls this centralizer back along
\(\pi_I\). Monomorphisms reflect commutation, and
`IsCentralIsogeny.torusCentralizer_comap` reflects centralization of a
torus through the central isogeny of the derived group. Finally
`maximalTorusCentralizer` in \(C_I\) identifies the resulting centralizer
with \(S_{\rm sc}\). This proves `mem_torus_of_stable_lift`, including
on the fppf cover used for lifted conjugation.

## Conjugation after a change of lift

Suppose \(y=kxk^{-1}\) on a covering test and the error
\(h\pi(k)^{-1}\) centralizes the image of the cover group. If \(k\)
commutes with \(b\), then \(a^{-1}k\) conjugates \(xb\) to
\(a^{-1}(yb)a\) on the same test. The new conjugator downstairs is
\(\pi(a)^{-1}h\). Its error is unchanged by commutation.
`LiftedConjugation.adjust` verifies both identities after pullback.
`adjust_stable_conj` applies this to torus points \(a,b\), using the
preceding result to commute \(k\) with \(b\). `adjust_ambient_conj`
uses \(b=1\) and the central error of the ambient conjugation.
