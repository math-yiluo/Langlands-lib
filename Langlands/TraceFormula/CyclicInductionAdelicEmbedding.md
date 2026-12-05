# The adelic restriction-of-scalars embedding `GL_m(𝔸_L) → GL_{ml}(𝔸_K)`

For a number field extension `L/K` and a `K`-basis `b` of `L` indexed by `Fin l`,
`Langlands.TraceFormula.CyclicInductionAdelicEmbedding` extends `ι_b : GL_m(L) → GL_{ml}(K)`
to the adelic groups and proves its basic properties. The rational embedding is the
basis-defined construction of Henniart–Herb (1995), §3.1, p. 139.

## Construction

- `adeleTensorSwap K L : Adeles L ≃+* Adeles K ⊗[K] L` is the inverse of the canonical algebra
  isomorphism `numberFieldAdeleTensorEquiv K L : L ⊗_K 𝔸_K ≅ 𝔸_L` followed by the exchange of the
  factors. It sends a principal adele of `a ∈ L` to `1 ⊗ a` (`adeleTensorSwap_algebraMap`) and the
  included adele of `x ∈ 𝔸_K` to `x ⊗ 1` (`adeleTensorSwap_adeleInclusion`).
  `placeRingHom_eq_map_adeleTensorSwap`: the map `placeRingHom K L i : 𝔸_L → K_i ⊗_K L` of
  `Langlands.TraceFormula.GeneralLinearBaseChangePlaceData` is `adeleTensorSwap` followed by the
  projection `𝔸_K → K_i` on the first factor.
- `adelicRestriction K L b m : GL_m(𝔸_L) →* GL_{ml}(𝔸_K)` applies `adeleTensorSwap` to the entries
  and then `algebraRestrictionEmbedding` for the basis `1 ⊗ b_k` of `𝔸_K ⊗_K L` over `𝔸_K`;
  `adelicRestrictionMatrix` is the same map on all matrices.

## Properties

- `baseChange_repr_adeleTensorSwap`, `adelicRestrictionMatrix_apply`: the entry of index
  `((i, k), (j, k'))` of the image of `X` is the `k`-th coordinate `adeleBasisEquiv K L b` of
  `X i j · b_{k'}`. Since these coordinates are continuous (module
  `Langlands.Global.NumberFieldAdeleModuleTopology`), `continuous_adelicRestrictionMatrix` and
  `continuous_adelicRestriction` follow.
- `adelicRestrictionMatrix_injective`, `adelicRestriction_injective`.
- `adelicRestrictionInverse` recovers `X i j` as `b_{k₀}⁻¹ ∑_k b_k x_k`, where `x_k` is the entry
  `((i, k), (j, k₀))` of the image, for a fixed index `k₀ = basisIndex K L b`
  (`adelicRestrictionInverse_adelicRestrictionMatrix`); it is continuous
  (`continuous_adelicRestrictionInverse`).
- `map_adeleProjection_adelicRestriction`: the component at a place `i` of `K` of the image of `X`
  is `algebraRestrictionEmbedding` for the basis `1 ⊗ b_k` of `K_i ⊗_K L` applied to the image of
  `X` under `placeRingHom K L i` (naturality, `algebraRestrictionEmbedding_baseChange_map`).
- `adelicRestriction_rational`: on rational matrices it is `restrictionEmbedding b m` followed by
  the diagonal map `GL_{ml}(K) → GL_{ml}(𝔸_K)`.
- `adelicRestrictionMatrix_scalar`: the scalar matrix of an included adele `x` of `K` goes to the
  scalar matrix of `x`.
- `adelicRestrictionMatrix_mul`, `adelicRestrictionMatrix_one`.

## Centralizers

Let `r' ∈ GL_m(L)` with `ι_b(r')` regular semisimple (separable characteristic polynomial).

- `exists_adelicRestrictionMatrix_eq_of_commute`: every matrix over `𝔸_K` commuting with
  `ι_b(r')` is the image of a matrix over `𝔸_L` (`mem_range_of_commute_restriction_baseChange` with
  `A = 𝔸_K`); `adelicRestrictionMatrix_adelicRestrictionInverse_of_commute` says that
  `adelicRestrictionInverse` gives it.
- `adelicRestrictionCentralizerEquiv r' hr` is the isomorphism of topological groups, given by
  `adelicRestriction`, of the centralizer of `r'` in `GL_m(𝔸_L)` with the centralizer of `ι_b(r')`
  in `GL_{ml}(𝔸_K)`. The inverse is built from `adelicRestrictionInverse`, applied to an element
  and to its inverse, and is continuous; injectivity of the embedding gives the group laws.
- `mem_twistedCentralizer_id_iff`: membership in the centralizer as `x δ = δ x`.

Henniart–Herb identify the common local centralizer in §3.4, p. 140, and §7.5, p. 166.
They compare the rational and adelic centralizers in §7.7, p. 168. The field containment
argument for the rational image is in §7.3, p. 165.
