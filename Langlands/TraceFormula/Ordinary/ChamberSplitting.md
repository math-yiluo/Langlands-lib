# Splitting by the intermediate Levi

This module derives a limit formula for the comparison of families in
Arthur, *A Stable Trace Formula I*, §3, p. 48. It uses the split into face
terms of `GMFamily.splittingFormula` in
`Langlands.LinearAlgebra.GMFamiliesSplittingProof`.

Take two scalar $(G,M)$-families $c,d$ in a finite dimensional real inner
product space with root set $R$ and Levi space $a$. The intended second
factor is a matrix coefficient of a normalized operator family. Assume
`OutsideSplitting.HasLimits` for $c$, with value $p(L)$ on every face
of Levi space $L$. For $d$, `PrimeLimits` means that the prime terms
$d'_Q(\lambda_Q)$ tend to $q(Q)$ along parameters approaching zero off
some finite set of hyperplanes. This allows different values for different
faces of a given Levi. The definition `grouped` sums them for a fixed
Levi space.

If $(cd)_M$ has limit $w$ through the complement of the restricted root
walls, `product` proves
$$
w=\sum_{L\in\mathcal L(M)} p(L)\sum_{Q:\,\mathfrak a_Q=L} q(Q).
$$
Here the index set is the finite set of Levi spaces in the root model.
The hypotheses include smoothness and wall compatibility of both families
and the indicated limits.

The proof combines three finite lists of exceptional vectors from the
pointwise splitting formula, the prime limits and the restricted roots.
Density of the complement of the corresponding hyperplanes gives a
nontrivial approach filter `regular` even in dimension zero. On that
filter the pointwise identity holds and each term has a limit. The lemma
`face_limit` identifies the Levi of a face represented by a point in $a$
with the Levi space for which that point is regular. Uniqueness of limits
and regrouping the finite sum by `faceSpace` give the formula.
