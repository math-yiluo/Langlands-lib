# Orbital integrals on an open subgroup of index at most two

Let `G` be a locally compact, second countable Hausdorff topological group with a measure `μ`, let `U` be an open subgroup of `G`, and let `δ ∈ U`. Write `G_δ` and `U_δ = G_δ ∩ U` for the centralizers of `δ` in `G` and in `U` (the twisted centralizers for the identity automorphism, `twistedCentralizer (MonoidHom.id _)`). Let `μ_{G_δ}` be a Haar measure on `G_δ` that is also right invariant, and let `μ_{U_δ}` be its restriction to `U_δ`, i.e. its pullback along the inclusion `centralizerInclusion : U_δ →* G_δ`. Let `ν` be a compatible quotient measure on `G_δ \ G` for `(μ, μ_{G_δ})` and `νU` one on `U_δ \ U` for the restriction of `μ` to `U` and `μ_{U_δ}`. The module compares the orbital integrals `orbitalIntegral δ ν f` and `orbitalIntegral δ νU (f|_U)` of a function `f : G → ℂ`.

## Main results

- `orbitalIntegral_eq_of_forall_mem`: if `U = G`, the two orbital integrals of `f` are equal.
- `orbitalIntegral_eq_of_centralizer_not_le`: suppose `μ` is also left invariant and finite on compact sets. Let `h₁ ∈ G_δ` with `h₁ ∉ U`, and suppose `h₁⁻¹ x ∈ U` for every `x ∉ U`, so that `G = U ⊔ h₁ U`. Then the orbital integral over `G` equals the one over `U`.
- `orbitalIntegral_eq_add_of_centralizer_le`: suppose `μ` is finite on compact sets and `G_δ ⊆ U`. Let `g ∉ U` with `x g⁻¹ ∈ U` for every `x ∉ U`, so that `G = U ⊔ U g`. If the orbit function of `f` is integrable for `ν`, then the orbital integral over `G` is the sum of the orbital integrals over `U` of `f|_U` and of `u ↦ f (g⁻¹ u g)`.

`OpenSubgroupOrbitalIntegralStatement` packages the three results as one proposition, for a Haar measure `μ` on `G` that is also right invariant, and `openSubgroupOrbitalIntegral` proves it from the three theorems.

These are the familiar relations between orbital integrals on a real group and on an open subgroup of index two, for example the identity component of a real reductive group whose component group has order two. When `G_δ` meets both cosets of `U`, the `G`-orbit of `δ` is the `U`-orbit. When `G_δ ⊆ U`, it is the union of the `U`-orbits of `δ` and of `g δ g⁻¹`.

## Supporting results

- `regular_of_isFiniteMeasureOnCompacts`, `leftQuotient_secondCountableTopology`, `isFiniteMeasureOnCompacts_map_of_isClosedEmbedding`, `isFiniteMeasureOnCompacts_add`: second countability passes from `G` to `H \ G`. On a locally compact, second countable Hausdorff space, a measure that is finite on compact sets is regular. Images under closed embeddings and sums keep finiteness on compact sets.
- `IsCompatible.eq_of_integral_quotientAverageReal` (weak uniqueness): for a closed subgroup `H` with a right invariant measure `μ_H` that is finite on compact sets and positive on open sets, a regular measure `ν'` on `H \ G` is the compatible measure `ν` if it satisfies the Weil formula `∫ avg_H F dν' = ∫ F dμ` for every real compactly supported continuous `F`. The proof lifts a compactly supported continuous function on `H \ G` to one on `G` with fibre average equal to it (`exists_positiveLifting_of_isMulRightInvariant`). Both measures then integrate it to the same value, and `Measure.ext_of_integral_eq_on_compactlySupported` gives `ν' = ν`.
- `subgroupQuotientMap` (with `_mk`, `_injective`, `range_`, `continuous_`, `isOpenMap_`, `isOpenEmbedding_`): for subgroups `K ⊆ G` and `K' ⊆ U` with `K' = K ∩ U`, the inclusion `U → G` induces an injective map `K' \ U → K \ G`. Its image is the image of `U`. If `U` is open, the map is an open embedding.
- `integral_comap_of_surjective`: integration along a surjective measurable embedding.
- `mul_mem_range_iff_of_index_two`, `integral_eq_add_of_index_two`: for a measurable embedding `e : V →* X` onto a subgroup of index two and `g` outside it, `∫_X F dμ = ∫_V F(e v) + ∫_V F(e v · g)` for a right invariant `μ` and the pulled-back measure.
- `mul_mem_range_iff_of_index_two_left`, `integral_eq_add_of_index_two_left`: the left-coset version `∫_X F dμ = ∫_V F(e v) + ∫_V F(g · e v)` for a left invariant `μ`.
- `isClosed_centralizer_id`, `mem_centralizer_subgroup_iff`, `centralizerInclusion`, `isOpenEmbedding_centralizerInclusion`, `measurableEmbedding_centralizerInclusion`, `mem_range_centralizerInclusion`: `G_δ` is closed, `U_δ = G_δ ∩ U`, and the inclusion `U_δ → G_δ` is an open embedding whose image consists of the elements of `G_δ` lying in `U`.
- `ccComp`: the restriction of a compactly supported continuous function along a closed embedding.
- `quotientAverageReal_mk_of_le`: if `G_δ ⊆ U`, the fibre averages over `G_δ` and over `U_δ` agree at points of `U`.

## Proofs

In each case the proof uses the subgroup quotient map `j : U_δ \ U → G_δ \ G`. The map is an open embedding because `U` is open. Its image is closed: in the first two cases `j` is surjective, and in the third the image is the image of `U`, whose preimage in `G` is `G_δ U = U`, a closed set because the open subgroup `U` is closed. So `j` is a closed embedding, and the images of `νU` are finite on compact sets and hence regular. Weak uniqueness then identifies `ν` with a combination of images of `νU`, which turns the orbital integral over `G_δ \ G` into orbital integrals over `U_δ \ U`.

- Index one: `j` is surjective. The fibre averages over `G_δ` and `U_δ` agree, so the image `j_* νU` satisfies the Weil formula on `G`, and `ν = j_* νU`.
- Centralizer meeting both cosets: `j` is surjective, because `G_δ x = G_δ (h₁⁻¹ x)` and `h₁⁻¹ x ∈ U` for `x ∉ U`. Splitting `G_δ = U_δ ⊔ h₁ U_δ` with the left-coset formula shows that, at `u ∈ U`, the `G_δ`-average of `F` is the sum of the `U_δ`-averages of `F|_U` and of `u ↦ F(h₁ u)`. Integrating against `νU` and applying the Weil formula on `U` gives `∫_U F + ∫_U F(h₁ ·)`. This equals `∫_G F` by the left-coset split `G = U ⊔ h₁ U`. Hence `ν = j_* νU`.
- Centralizer inside `U`: with `k` the composite of `j` and right translation by `g`, the images of `j` and `k` are `G_δ \ G_δ U` and its translate by `g`. The fibre averages of `F` at `j q` and `k q` are the `U_δ`-averages of `F|_U` and of `u ↦ F(u g)`. With the right-coset split `G = U ⊔ U g`, the measure `j_* νU + k_* νU` satisfies the Weil formula, so it equals `ν`. The orbit function at `u g` is `f(g⁻¹ u⁻¹ δ u g)`, which gives the second term.
