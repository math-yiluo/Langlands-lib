# Structural laws for inner abelianization

The theorem `innerLaws` proves `InnerLawsStatement` in `SpecialBracketReduction`.
These are the structural facts used in the cochain description of the
inner abelianization. Write \(H\) for the quasi-split group `L.group` and
\(\rho:C\to H\) for the composite `R.πG ≫ R.dG` from the simply connected
cover of its derived subgroup.

## The action and the two fixed subgroups

Apply the closed subgroup case of `liftedConjugation` to the identity of
\(H\). Its image is all of \(H\), with centralizer \(Z(H)\), and the map on
geometric adelic points is surjective. This gives existence, uniqueness,
multiplication, composition, the action of cover points and compatibility
with Galois. `LiftedConjugation.project` identifies the projection with
ordinary conjugation because the ambiguity in the local lift lies in the
center of \(H\).

A geometric point in the scheme center stays central after every pullback.
In particular its diagonal image commutes with every geometric adelic
point, and its Galois translates are central. For a central point of \(C\),
pulling the diagonal image back along the flat cover in the definition of
lifted conjugation shows that the local conjugator fixes it.

For the torus assertion, let \(T_{\rm sc}\) be the maximal torus in \(C\)
of the resolution. The preimage under \(\rho\) of the centralizer of
\(\rho(T_{\rm sc})\) equals \(T_{\rm sc}\). Indeed, first remove the
monomorphism of the derived group, then reflect centralization through
the central isogeny and use `maximalTorusCentralizer`. By `R.r_spec`,
\(\rho(T_{\rm sc})\) factors through the ambient torus \(T\). Both \(T\)
and \(Z(H)\) centralize this image. `LiftedConjugation.IsAction.fixes_torus`
therefore shows that \(T\) acts trivially on \(T_{\rm sc}\).

## Lifts and descent

If \(\rho(c)\) is central, `Enlargement.commute_lift_of_semisimple`
applied to the identity of \(C\) reflects commutation with every test
point. Thus \(c\) lies in the scheme center. For the other lifting law,
`geometricCoverFactorization` writes \(x=\rho(X)z\) with \(z\) central,
so \(x\rho(X)^{-1}=z\). Over the geometric adeles, `wideCoverTorus`
supplies the required factorization into the images of \(C\) and \(T\).

Finally `phiAdelic_eq` cancels the origin in `D.linearPart g`, leaving
the image \(y\) of the extended point under `D.psiAdelic`. If \(u\) is
the diagonal image of `D.u σ`, then `psiAdelic_action_extend` gives
\(\sigma(y)=u^{-1}yu\). Multiplication on the left by \(u\) gives the
descent equation \(yu=u\sigma(y)\). These arguments use the resolution
and the inner form without further use of the special point hypothesis.
