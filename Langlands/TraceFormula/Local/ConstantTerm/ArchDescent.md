# The constant term on archimedean orbital quotients

`ArchDescentStatement` states the test map, the normalized orbital identity
and the induced map on invariant quotients of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, p. 34
and I.3.1, pp. 56–57, in the real and complex rational point coordinates
of `ArchLevi`. The constant term uses Waldspurger, *La formule des traces
locale tordue*, §5.4, p. 125. The page of `Basic` explains the formula.

## Fixed data

Take `ArchLevi α β` for `G`, `M` over a real or complex field, with
finite-dimensional real Lie group charts on their rational points.
Use `Transfer.Archimedean.SourceData` on both sides. These data include
connected reductivity, finite geometric outer order, a character with
continuous complex values, a Haar measure and orbital measures for the
full stabilizers at strongly regular points.

`ArchCompatible L D R` requires restriction of the ambient character to
the Levi, triviality on the radical and a common Haar measure on each
matched centralizer. More precisely if `p` and `q = j(p)` are both
strongly regular, `i` must induce a topological group isomorphism of the
full centralizers on rational points that preserves their chosen Haar
measures. The character may be nontrivial on a centralizer. In that
case both orbital integrals vanish by the convention of `weightedOrbit`.
Absolute convergence for compact smooth tests on these source groups
is part of `Transfer.Archimedean.orbitalIntegrals`.

## Statement

Let `X` and `Y` be the spaces of compactly supported smooth complex
manifold tests on `G(F)` and `M(F)` in the chosen twisted coordinates.
The subspaces `A` and `B` in the statement are specified exactly by
vanishing of all the respective `sourceOrbital` integrals on strongly
regular points. These integrals are taken before multiplication by the
discriminant factors. This is the common-kernel description used by
`WeightedReal.realSourceKernel` for real points.

There is a unique complex-linear map `T : X/A → Y/B` with the following
properties for every compatible `L'` with the same `i` and `j`. There
exists an analytic chart realizing `L'`, and for every such chart `P`
there is a complex-linear test map `S : X → Y` satisfying all of the
following.

* `S` is continuous for `WeightedReal.testTopology` on both spaces.
* `S f` is given pointwise by `P.constantTerm D.dg R.dg D.ω f.val`,
  with the measure on `U × K` derived from the two group Haar measures.
* `T [f] = [S f]` for every `f`.
* If `p` and `q = j(p)` are both strongly regular, then
  `targetRoot p · sourceOrbital R p (S f) = targetRoot q · sourceOrbital D q f`.

The same `T` works for all these parabolics and compact subgroups.
The identity in the last clause only compares points strongly regular
on both sides. The quotient in the preceding clause uses every strongly
regular Levi point. Passing from the identity to this quotient requires
separation on the common regular locus, for example by varying a central
parameter and using continuity of the orbital integrals. The statement
does not assume that separation or the Jacobian and discriminant identities.
