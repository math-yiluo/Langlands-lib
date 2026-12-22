# Dense inclusion of two-factor Hecke tests into the product Schwartz space

The module `Langlands.TraceFormula.Ordinary.ArchProductDensityProof` proves the
statement `ArchProductDensityStatement` of
`Langlands.TraceFormula.Ordinary.ArchProductHecke`, as the theorem

  `archProductDensity : ArchProductDensityStatement.{u, v, w, t}`.

Let `G` and `H` carry real reductive structures `R` and `T`, and let `Z ≤ G`, `Y ≤ H` be
central subgroups with continuous unitary characters `ζ`, `η`. Let `π : G →* Q` and
`ρ : H →* P` be continuous, open, surjective homomorphisms with kernels `Z` and `Y`.
Then the two-factor Hecke space `archHeckeProduct R T Z ζ Y η` includes continuously,
injectively and densely into the product Schwartz space
`archSchwartzProduct R T Z ζ Y η π d ρ k`. The Hecke space consists of smooth
`prodCharacter ζ η`-equivariant functions on `G × H`, compactly supported modulo
`Z × Y` and of finite type under the two-sided actions of the maximal compact
subgroups in both factors. The topology on it is the inductive limit over fixed
supports and types of the mixed derivative topologies. The product Schwartz space
carries the seminorms

  `sup_x |D_{p,q} F (x)| · Ξ(π x₁)⁻¹ (1 + σ(π x₁))^s · Ξ'(ρ x₂)⁻¹ (1 + σ'(ρ x₂))^{s'}`,

where `D_{p,q}` is the mixed invariant derivative along the words `p` in the first
factor and `q` in the second. Here `Ξ = sphericalXi d` and `σ = S.cartanLength` on `Q`,
and `Ξ' = sphericalXi k` and `σ' = U.cartanLength` on `P`. The weights in the two
factors are independent, each pulled back from its own quotient group.

## Proof

`TestModel.DenseInclusion` asks for a continuous linear map that keeps values, is
injective and has dense range.

* The map is `archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ`
  (`Langlands.TraceFormula.Ordinary.ArchProductInclusion`).
  `archHeckeProductInclusion_apply` gives value-preservation, and
  `archHeckeProductInclusion_injective` gives injectivity. The map is continuous
  because, on a fixed support, each product seminorm is bounded by the uniform norm
  of one mixed derivative on a compact set.
* Dense range takes two closure steps.
  - `ArchProduct.mem_closure_supported`
    (`Langlands.TraceFormula.Ordinary.ArchProductTruncation`) puts every product
    Schwartz test in the closure of the tests supported over a compact subset of
    `(G ⧸ Z) × (H ⧸ Y)`. These are obtained by cutting off in each quotient variable
    separately.
  - `mem_closure_range_archHeckeProductInclusion`
    (`Langlands.TraceFormula.Ordinary.ArchProductCompactApproximation`) puts each such
    compactly supported test in the closure of the range of the inclusion. It averages
    on both sides over the maximal compact subgroups in both factors, with weights of
    finite translation type. It differentiates under the integral using
    `Langlands.TraceFormula.Ordinary.ArchProductAverage`.

  The range closure is closed, so `closure_minimal` combines the two inclusions.
