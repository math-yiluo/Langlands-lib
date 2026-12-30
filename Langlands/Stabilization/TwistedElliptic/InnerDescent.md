# Affine descent for a semilinear action

Let \(K/F\) be a Galois extension, possibly infinite. Suppose \(P\) is
the scalar extension of an affine \(F\)-scheme \(X\) to \(K\), with
projections \(p\) to \(\operatorname{Spec} K\) and \(x\) to \(X\).
Let \(\alpha_\sigma\) be a right action on \(P\) over the corresponding
maps of \(\operatorname{Spec} K\). Assume that the maps
\(x\circ\alpha_\sigma\) vary locally constantly in the Krull topology.
`InnerDescent.descend` constructs an affine \(F\)-scheme \(Y\) and a
Galois invariant map \(q:P\to Y\) exhibiting \(P\) as the scalar
extension of \(Y\). Every invariant map from \(P\) to an affine scheme
factors through \(q\).

The construction uses the action on the coordinate ring \(A\) of \(P\).
Write \(B\) for its fixed subalgebra. The key step is to show that
\(K\otimes_F B\to A\), given by multiplication, is bijective.

* `descent_injective` checks that the kernel is stable under conjugating
  the coefficients of \(K\). By `GaloisIdealDescent.map_groundIdeal_eq`
  this ideal is extended from its contraction to \(B\). The contraction
  is zero because the restriction to \(B\) is the inclusion.
* `mem_range_of_open` treats any \(a\in A\) with open stabilizer.
  Choose a finite Galois subextension \(E/F\) whose fixing subgroup
  fixes \(a\). For \(b\in E\) the sum
  \(\sum_{g\in\operatorname{Gal}(E/F)}g(b)\,\widetilde g(a)\)
  is independent of the chosen lifts \(\widetilde g\) and is invariant
  by reindexing. The coefficient identity
  `GaloisDescent.sum_galBasis_mul_galCoeff` expresses \(a\) as a linear
  combination of these sums by selecting the identity automorphism.

The functions from \(X\) have open stabilizer by local constancy.
Together with \(K\) they generate \(A\) by the pushout property of
coordinate rings, proving surjectivity. Taking spectra gives the desired
pullback square with \(Y=\operatorname{Spec} B\). An invariant map to
an affine scheme induces a ring map landing in \(B\), giving the
factorization.

The separate lemma `fixed_point` descends an invariant \(K\)-point of
an affine scheme to an \(F\)-point. Its coordinate map takes values in
the fixed field, which is the image of \(F\).
