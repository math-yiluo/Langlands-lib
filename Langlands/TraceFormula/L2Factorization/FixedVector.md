# A nonzero vector fixed at almost all places

Module `Langlands.TraceFormula.L2Factorization.FixedVector`.

* `exists_unramified_vector`: let `P` be an irreducible subrepresentation of the canonical
  `L²([G])` and `U v` compact open subgroups at the finite places forming a uniformly integral
  family (`IsUniformlyIntegral` of `extendFinite U`). Then there are a finite set `E` of finite
  places and a nonzero `x₀ ∈ P` fixed by every `R(k)`, `k ∈ RestrictedTensor.compactTail U E`
  (the adelic points with trivial archimedean component, trivial components at `E` and
  `v`-components in `U v` at the other finite places); in particular `x₀` is fixed by
  `R(ofPlace v u)` for `v ∉ E` and `u ∈ U v` (`RestrictedTensor.ofPlace_mem_compactTail`).

  Proof. `P` is closed, hence complete, and `R` restricts to an action of `G(𝔸_F)` on `P`
  (`IsotypicTrace.restrictAction`) that preserves norms and has continuous orbit maps. Since
  `P ≠ 0`, the Library's `RestrictedTensor.exists_tailProjection_ne_zero` gives a finite set `E`
  for which the orthogonal projection `RestrictedTensor.tailProjection U π E` of `P` onto the
  vectors fixed by `compactTail U E` is nonzero. Choose `y ∈ P` with nonzero projection and let
  `x₀` be that projection; it is fixed by every point of `compactTail U E`
  (`RestrictedTensor.act_tailProjection`).
