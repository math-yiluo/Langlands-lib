# Approximating compactly supported product tests by two-factor Hecke tests

The module `Langlands.TraceFormula.Ordinary.ArchProductCompactApproximation` proves
that a product Schwartz test on `G × H` supported over a compact subset of
`(G ⧸ Z) × (H ⧸ Y)` is a limit of two-factor Hecke tests. The topology is that of the
product Schwartz space. Here `G`, `H` carry real reductive structures `R`, `T`, the
subgroups `Z`, `Y` are central with characters `ζ`, `η`, and two-factor Hecke tests are
the elements of `archHeckeProduct R T Z ζ Y η`. Together with a truncation argument,
which reduces arbitrary product Schwartz tests to compactly supported ones, this gives
the density half of `ArchProductDensityStatement`. This module does not contain the
truncation argument. The inclusion map is `archHeckeProductInclusion`, from
`Langlands.TraceFormula.Ordinary.ArchProductInclusion`.

The method is averaging over the maximal compact subgroups `K₁` of `G` and `K₂` of `H`,
on both sides in both factors. It extends to two factors the single-factor argument in
which compact-finite averages approximate a function on a fixed piece of the inductive
limit.

## Statements

`ArchProduct.mem_closure_range_heckeInclusion`: let `Z`, `Y` be central and closed, and
let the weights `Ξ, σ` and `Ψ, τ` satisfy `WeightData`. If `F` is a test of
`schwartz R T Z ζ Y η Ξ σ Ψ τ` with `F ∈ supported Z Y C` for a compact
`C ⊆ (G ⧸ Z) × (H ⧸ Y)`, then `F` lies in the closure of the range of
`heckeInclusion R T ζ η hZ hY hZc hYc h₁ h₂`.

`mem_closure_range_archHeckeProductInclusion` (namespace
`Langlands.TraceFormula.Ordinary`) is the case of the quotient weights of
`archSchwartzProduct R T Z ζ Y η π d ρ k`. Its hypotheses are those of
`archHeckeProductInclusion` together with `∃ C, (F : G × H → ℂ) ∈ supported Z Y C`, and
its conclusion is
`F ∈ closure (Set.range (archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ))`.

## Proof

The parameter space is the compact group `X = (K₁ × K₁) × (K₂ × K₂)`
(`Pair R × Pair T`) with its Borel structure and the normalized Haar measure `μ`. The
parameter map is
`pairMap R T ((k₁, k₂), (l₁, l₂)) = ((k₁⁻¹, k₂), (l₁⁻¹, l₂))`, so the average from
`Langlands.TraceFormula.Ordinary.ArchProductAverage` is

  `biAverage μ (pairMap R T) a f (x₁, x₂) = ∫ a(m) f(k₁⁻¹ x₁ k₂, l₁⁻¹ x₂ l₂) dμ(m)`.

1. *Enlarged support.* Let `C'` be the image of `X × C` under
   `(m, (u, v)) ↦ (k₁ u k₂⁻¹, l₁ v l₂⁻¹)`, computed in the quotient groups. It is a
   compact set. Every average of `F` is supported over `C'`
   (`exists_ne_zero_of_biAverage_ne_zero`), and so is `F` itself (the parameter `1`).
2. *The piece.* `piece R T ζ η C'` is the space of smooth functions, equivariant for
   `prodCharacter ζ η`, supported over `C'`. It carries `pieceTopology`, the topology of
   compact-open convergence of all mixed derivatives (`isInducing_jet`). Every average
   of `F` lies in the piece: smoothness comes from `biAverage_calculus`, and equivariance
   from `biAverage_mem_equivariantSpace`, because central elements commute with the
   translations.
3. *Approximation in the piece.* By `biAverage_calculus`, for each pair of words
   `(p, q)` there is a continuous kernel on `X × (G × H)`. Its value at the identity
   parameter is the mixed derivative of `F` (`fam_biTranslate_one`, `pairMap_one`), and
   its `a`-average is the mixed derivative of the `a`-average of `F`.
   `Arch.mem_closure_finite_kernelAverage` approximates the whole family of
   identity values at once, in the product of the compact-open topologies, by such
   averages with weights `a` of finite translation span (`finiteWeights`). Pulled back
   along the jet map, this puts `F` in the closure of these averages in the piece.
4. *Finite types.* An average against a weight of finite translation span has finite
   compact type in the sense of `types R T`, so it is a two-factor Hecke function
   (`biAverage_mem_types`). Translating the average by `p ∈ X` on both sides in both
   factors gives the average against a left translate of the weight
   (`biAverage_translate`, from the left invariance of `μ`). So all translates lie in
   the image of the finite-dimensional translation span of `a` under the linear map
   `biAverageLinear`. `Arch.finiteRows` turns this into a finitely generated space
   containing all the compact slices.
5. *Passage to the Schwartz space.* The inclusion of the piece into the product
   Schwartz space is continuous (`continuous_piece`). As in the continuity proof of
   `heckeInclusion`, `exists_bound` bounds each product seminorm on a fixed support by
   a constant times the uniform norm of one mixed derivative on a compact set
   (`piece_le_weighted` gives finiteness of the seminorms). The image of the
   approximating averages lies in the range of `heckeInclusion`, which gives the
   statement.
