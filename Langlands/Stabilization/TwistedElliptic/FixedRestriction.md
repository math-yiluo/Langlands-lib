# Detecting invariant characters on an elliptic centralizer

`Centralizer.invariant_restriction_injective` proves the injectivity needed
for the character index calculation in
[RestrictionComparison](RestrictionComparison.md). Write \(X=X^*(G)_F\)
for the rational characters, \(\sigma=\theta^*\), and \(I\) for the stable
centralizer of the elliptic point \(p\). The composite
\[
 X^\sigma \longrightarrow X_\sigma \longrightarrow X^*(I)_F
\]
is injective under `SplitRegular θ`, `SplitCentreStatement`,
`SplitMeasureStatement` and the split Haar compatibility carried by
`EllipticMeasures`. This is a split-space argument for the injectivity
part of the lattice comparison following Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §6.4, (6.4.14), pp. 100–101.
The size of the cokernel is a separate question.

## Projection

Let \(V=\operatorname{Hom}(X,\mathbb R)\), \(d(\ell)=\ell\circ\sigma-\ell\)
and \(q:V\to V/\ker d\). Factor \(d=\widetilde d q\). Split regularity
makes \(\bar d=q\widetilde d\) invertible. The map `splitProjection` is
\[
 P=1-\widetilde d\,\bar d^{-1}q.
\]
Since \(qP=0\) and \(P\) fixes \(\ker d\), it projects onto the fixed
space. For \(\chi\in X^\sigma\), every functional in the image of \(d\)
vanishes on \(\chi\), so \(P(\ell)(\chi)=\ell(\chi)\).

## From Haar compatibility to pointwise vanishing

Suppose \(\chi|_I=0\). Choose the normalized measure on the positive
split centre of \(I\) given by the split measure statement.
The set in \(G(\mathbb A_F)\) on which the logarithm of \(\chi\) is
nonzero is open. Its preimage on the positive split centre of \(I\) is
empty by functoriality of character logarithms. The two pushforward
measures in `CompatibleSplitHaar` agree, so the preimage on the positive
twisted centre has measure zero. An open nonempty preimage would have
positive Haar measure. This proves `CompatibleSplitHaar.log_zero`.

By the split centre statement every \(P(\ell)\) is the logarithm of a
point of the positive twisted centre. Thus every real functional vanishes
on an invariant \(\chi\) with trivial restriction. In particular the
integral dual, composed with \(\mathbb Z\hookrightarrow\mathbb R\),
vanishes there. Freeness of \(X\) makes evaluation into the double dual
injective, which gives \(\chi=0\).
