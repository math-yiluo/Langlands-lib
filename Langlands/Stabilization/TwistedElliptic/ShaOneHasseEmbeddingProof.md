# Specialization through a finite Galois level

`shaOneHasseEmbedding` proves `ShaOneHasseEmbeddingStatement` for affine
groups of finite type over number fields in any universe. The key is to
work over a finite Galois extension that already contains the coefficients
of the adelic trivialization. The proof uses the finite-level comparison
lemmas of `Langlands.Stabilization.Elliptic.FirstObstructionHasse`.

## Recovering the scheme cocycle

Let \(z\) represent an adelically trivial Galois class. Choose a point
\(x\in G(\bar F\otimes_F\mathbb A_F)\) satisfying
\[
  \operatorname{diag}(z_\sigma)=x\,\sigma(x)^{-1}.
\]
By `Elliptic.exists_levelMap_eq` choose a finite Galois subextension
\(E/F\) of \(\bar F\) and a point \(y\in G(E\otimes_F\mathbb A_F)\)
whose extension is \(x\). The subgroup fixing \(E\) fixes \(x\), so
`Elliptic.eq_one_of_mem_fixingSubgroup` gives \(z_\sigma=1\) on this
subgroup by injectivity of the diagonal map. `GaloisCocycleFiniteRecovery`
then gives a cocycle \(b\) on \(\operatorname{Gal}(E/F)\) with values
in \(G(E)\) recovering \(z\) by inflation and coefficient extension.
By `Elliptic.affineMap_includeLeft_value`, its diagonal image is the
coboundary of \(y\).

`GaloisCocycle.ofValues` realizes \(b\) on the cover \(\operatorname{Spec} E\).
For each infinite and finite place \(v\), apply
`Elliptic.isTrivial_baseChange_ofValues` to the projection
\(\mathbb A_F\to F_v\). This gives triviality on the pullback cover at
\(v\). Refining to the algebraic closure preserves local triviality and
recovers the values of \(z\) by `value_refine`, `value_ofValues` and
`GaloisCocycleFiniteRecovery.extend_value`. This proves
`ShaOne.exists_locallyTrivial_cocycle`.

## Injectivity and finiteness

Choose such representatives for each class and send it to the class of
the resulting scheme cocycle. If two images agree, their representatives
are cohomologous on the algebraic closure cover. The map
`TwistedConjugacy.schemeClasses` sends this equality to equality on
Galois cohomology. The setoid on locally constant cocycles is the pullback
of the same Galois relation, giving equality of the original classes by
`ShaOne.eq_of_mk_eq`. This proves injectivity for these choices.

For `finite_shaOne_of_finite_hasseKernel`, connected reductivity supplies
affineness and smoothness, hence the finite type hypothesis. The embedding
transfers finiteness from `NumberFieldHasseKernel F G` to `ShaOne G`.
