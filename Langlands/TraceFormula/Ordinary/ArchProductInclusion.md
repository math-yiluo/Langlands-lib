# The continuous inclusion of two-factor Hecke tests into the product Schwartz space

The module `Langlands.TraceFormula.Ordinary.ArchProductInclusion` constructs the
continuous linear inclusion of the two-factor Hecke space
`archHeckeProduct R T Z ζ Y η` (smooth functions on `G × H`, equivariant for the
character `prodCharacter ζ η` of `Z.prod Y`, compactly supported modulo `Z × Y`, of
finite type under the two pairs of compact actions) into the product Schwartz space.
It is the two-factor analogue of `archCompactInclusion` and `archHeckeToSchwartz` in
`Langlands.TraceFormula.Ordinary.ArchCompactInclusion`, and it is the inclusion part
of the statement `ArchProductDensityStatement`; the density part is not treated here.

## Contents

All declarations below live in the namespace
`Langlands.TraceFormula.Ordinary.ArchProduct` unless stated otherwise.

**Supports.** `support_first_subset` and `support_mixed_subset`: the mixed invariant
derivative `mixed R T p q F` (left-invariant and right-invariant derivatives in the
first factor along the words `p`, in the second factor along `q`) has support inside
every closed set containing the support of `F`. The proof applies the single-factor
`Arch.support_mixed_subset` to each slice `g ↦ F (g, y)` and uses
`first_apply : (first R T p F) x = (Arch.mixed R p (slice R T x.2 F)) x.1`, together with
the swap of the two factors.

**Central equivariance.** `isEquivariant_prod_iff` splits equivariance for
`prodCharacter ζ η` on `Z.prod Y` into equivariance in each variable separately.
`mixed_isEquivariant` shows that mixed derivatives of an equivariant smooth function
are equivariant, when `Z` and `Y` are central (central elements commute with the
one-parameter subgroups used to differentiate).

**Weights.** `WeightData Z Ξ σ` collects the hypotheses on the weights of one factor:
`Ξ` and `σ` are continuous, `Ξ > 0`, `σ ≥ 0`, and both are invariant under left
multiplication by `Z`. `weightData_comp` proves these for the quotient weights
`sphericalXi d ∘ π` and `S.cartanLength ∘ π` of a continuous homomorphism `π` with
kernel `Z`, which are the weights of `archSchwartzProduct`.

**The bound at fixed support.** `exists_bound`: for a compact set `C` of
`(G ⧸ Z) × (H ⧸ Y)` and exponents `s, s'`, there are a compact set `K ⊆ G × H` and a
constant `M ≥ 0` such that for every equivariant smooth `F` supported over `C` and all
words `p, q`,

  `bound R T Ξ σ Ψ τ ((p, s), (q, s')) F ≤ ‖(D_{p,q} F)|_K‖_∞ · M`,

where `bound` is the weighted supremum
`sup_x |D_{p,q} F (x)| · Ξ(x₁)⁻¹ (1 + σ(x₁))^s · Ψ(x₂)⁻¹ (1 + τ(x₂))^{s'}`.
The compact set is `K₁ × K₂` with `K₁`, `K₂` compact lifts of the projections of `C`
(`CentralCharacterTestSupport.exists_isCompact_image_superset`); every point of the
support of `D_{p,q} F` is a central translate of a point of `K₁ × K₂`, and both
`|D_{p,q} F|` and the weight are invariant under such translates. `M` bounds the
continuous weight on `K₁ × K₂`.

**The inclusion.** `heckeFunctions_le_weighted` deduces that two-factor Hecke
functions have all product seminorms finite. `heckeInclusion` is the resulting
continuous linear map
`(archHeckeProduct R T Z ζ Y η).Tests →L[ℂ] (schwartz R T Z ζ Y η Ξ σ Ψ τ).Tests`
for weights satisfying `WeightData`. Continuity is checked on each piece of the
inductive limit (support over `C`, compact type `E`): by `exists_bound` each product
seminorm is bounded on the piece by a constant times the uniform norm of a mixed
derivative on a fixed compact set, and the mixed derivatives are continuous for the
piece topology into the compact-open topology (`continuous_derivative`).
`heckeInclusion_apply` and `heckeInclusion_injective` record that the map keeps values
and is injective.

**Specialisation** (namespace `Langlands.TraceFormula.Ordinary`).
`archHeckeProductInclusion` is `heckeInclusion` for the weights of
`archSchwartzProduct R T Z ζ Y η π d ρ k`, given continuous homomorphisms `π`, `ρ`
with kernels `Z`, `Y`; the kernels are closed since the targets are Hausdorff
(`isClosed_of_ker_eq`). `archHeckeProductInclusion_apply` and
`archHeckeProductInclusion_injective` give the value-preservation and injectivity
clauses of `TestModel.DenseInclusion`.
