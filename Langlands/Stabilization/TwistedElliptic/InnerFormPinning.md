# Pinning the twist of a rational chart

`exists_pinnedTwist` proves the splitting step in the rational-chart
form of J.-P. Labesse, *Stable twisted trace formula, elliptic terms*
(2004), §III.2, pp. 498–499, Lemma III.2.1. It gives the pinned twist and
the compatibility equation used in `TwistedInnerFormStatement`.

Let \(F\) have characteristic zero. Given a quasi-split group \(H\), an
\(F\)-automorphism \(\theta\) of \(G\), and a geometric isomorphism
\(e:G_{\bar F}\to H_{\bar F}\), assume that on geometric points
\[
 e(\sigma g)=u_\sigma\,\sigma(e(g))\,u_\sigma^{-1}.
\]
The conclusion supplies an \(F\)-automorphism \(\psi\) of \(H\), a point
\(r\in H(\bar F)\), and a Galois-compatible pinning with a pinned
self-isomorphism over \(\bar F\) inducing \(\psi_{\bar F}\), such that
\[
 e\circ\theta_{\bar F}
 =\operatorname{Int}(r)\circ\psi_{\bar F}\circ e .
\]
Here \(e\) plays the role of Labesse's group isomorphism and \(\psi\)
that of his \(\theta^*\). The point \(r\) records the image of the
supplied chart origin in the new chart.

## Proof

Choose a pinning by `quasiSplitClosurePinning` and use
`PinnedTwist.exists_pinned` to write
\(e\theta_{\bar F}e^{-1}=\operatorname{Int}(r)\circ f\) with \(f\)
pinned. To descend \(f\), `PinnedTwist.discrepancy` compares the two
expansions of \(e(\theta(\sigma g))=e(\sigma(\theta g))\).
The conjugating factors on the two sides are respectively \(r f(u_\sigma)\)
and \(u_\sigma\sigma(r)\). Since \(e\) is surjective on geometric points,
for every \(y\in H(\bar F)\) this gives
\[
 \sigma(f(y))=n_\sigma f(\sigma y)n_\sigma^{-1},
 \qquad n_\sigma=(u_\sigma\sigma(r))^{-1}r f(u_\sigma).
\]
The argument uses the group descent law alone. `group_descent_on_points`
transfers it to sections over \(\operatorname{Spec}\bar F\), and
`compatible_on_points` evaluates the factorization there.

`PinnedTwist.inner_on_schemes` lifts the pointwise identity to
\({}^{\sigma}f=\operatorname{Int}(n_\sigma)\circ f\) as morphisms.
The coefficient action on the image of a section is computed by pulling
back the section and the morphism along \(\operatorname{Spec}\sigma\)
and then applying the descent identification. This follows by projecting
to the original group using `baseChangeSectionHom_comp_descent_fst`.
Specializing the formula to the identity and cancelling the identification
against its inverse gives the action of `descentConjugate` on points.
The coefficient action is bijective, so the two morphisms agree at every
geometric point. Smoothness gives reducedness, and `hom_ext_rationalPoints`
applies by finite type and separatedness. Finally `PinnedTwist.descends`
gives \(\psi\). Substitution into the original factorization yields the
required compatibility equation.
