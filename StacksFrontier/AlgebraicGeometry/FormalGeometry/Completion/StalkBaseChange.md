# Completed stalks after base change to the completed local base

Let \(A\) be a local ring with finitely generated maximal ideal
\(\mathfrak m\), and let \(X\) be an \(A\)-scheme. Write
\(Y=X\times_{\operatorname{Spec}A}\operatorname{Spec}\widehat A\).
For \(q\in Y\) whose image \(p\in X\) lies over the closed point of
\(\operatorname{Spec}A\), `AlgebraicGeometry.stalkMapAdicCompletionEquiv`
gives a ring isomorphism
\[
\widehat{\mathcal O_{X,p}}\;\simeq\;\widehat{\mathcal O_{Y,q}}.
\]
Each stalk is completed at its own maximal ideal. The lemma
`stalkMapAdicCompletionEquiv_toRingHom` identifies the forward homomorphism
with `adicCompletionMap` of the stalk map. It therefore acts on each finite
quotient by reducing the stalk map. The lemma
`stalkMapAdicCompletionEquiv_algebraMap` says that the isomorphism sends the
image of a germ to the image of its pullback. This is the comparison in the
Stacks Project, *Resolution of Surfaces*, §11, Lemma 11.1, p. 29
(version `ed88ff78`). [Stacks 0BG5](https://stacks.math.columbia.edu/tag/0BG5).

On an affine chart with coordinate ring \(B\), put \(B'=B\otimes_A\widehat A\).
Write \(\mathfrak p\) and \(\mathfrak q\) for the corresponding primes in
\(B\) and \(B'\). Since \(\mathfrak mB\subseteq\mathfrak p\), each
\(B/\mathfrak p^n\) is killed by \(\mathfrak m^n\). The isomorphism
\(A/\mathfrak m^n\simeq\widehat A/\mathfrak m^n\widehat A\) identifies this
quotient with \(B'/\mathfrak p^nB'\). The case \(n=1\) identifies
\(\mathfrak pB'\) with \(\mathfrak q\). Localizing these quotient
isomorphisms identifies the quotients of \(B_{\mathfrak p}\) and
\(B'_{\mathfrak q}\) by the powers of their respective maximal ideals.

The identifications respect the transition maps and the maps from the local
rings. Applying them componentwise in the inverse limits gives the
isomorphism of completions. For an arbitrary element of the inverse limit,
choose a representative of its component at level \(n\). The levelwise
formula identifies the forward homomorphism with `adicCompletionMap` at
that level. The commutative square between stalks and affine localizations
then identifies the induced map on the completed stalks as a composition
of three bijections. This supplies both the equivalence and its formula on
germs.

The Lean proof is adapted from `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/StalkBaseChange.lean`
in AxiomMath/Stacks, commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`.
The induced map of adic completions, `adicCompletionMap`, is the definition of
`StacksFrontier/RingTheory/AdicCompletion/CompletionMap.lean`, which the file imports through
`StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties`. The affine-chart argument uses that the projection
\(Y\to X\) is affine. The file names the resulting ring equivalence and
its compatibility with the stalk map. The source is distributed under the
Apache License, Version 2.0. [AxiomMath/Stacks source](https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/StalkBaseChange.lean),
[license](../../../../licenses/Stacks/LICENSE).
