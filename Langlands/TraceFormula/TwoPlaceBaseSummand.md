# A base summand of `L²([Aˣ])` with prescribed local components

Module: `Langlands.TraceFormula.TwoPlaceBaseSummand`.

## Statements

* `SummandFactorization.exists_equiv_of_embedding hG W hWinv P i hinj D v ρ hρ hirr j hj0 hjP hj`:
  let `W i` be closed invariant subspaces of the canonical `L²([G])` and `P` a subspace on which
  the orthogonal projection onto `W i` is injective. Let `D` be factorization data of `W i`
  (`SummandFactorization`). A smooth irreducible representation `ρ` of the local group `G(F_v)`
  that maps equivariantly by a nonzero linear map into `P` is then equivalent to the local
  component `D.ρ v`.
* `not_finiteDimensional_of_embedding`: in the same situation, if the space of `ρ` is infinite
  dimensional then so is `W i`.
* `nonempty_equiv_comp_of_intertwining σ τ c f hcf e he`: a linear equivalence `e` with
  `e (τ (c y) x) = σ y (e x)` gives an equivalence of `σ ∘ f` with `τ`, for a right inverse `f` of
  the homomorphism `c`.
* `exists_twoPlaceBaseSummand`: let `r ≥ 1` (hypothesis `hr : 1 ≤ r`). Let `A` be a central
  division algebra over a number field `E`, given as a ring with `0 ≠ 1` in which every nonzero
  element is a unit, with unit group `G'` whose canonical quotient is compact. Let `P₁` be a
  Hilbert sum family of closed invariant subspaces of `L²([G'])` with factorization data `D₁`.
  Let `p₁`, `p₂`, `u` be distinct finite places, with `E_{p_j} ⊗ A ≃ Δ_j` (division algebras
  with their module topology) and a matrix chart `su : E_u ⊗ A ≃ M_{r+1}(E_u)`. Let `B` be an
  irreducible admissible representation of `Δ₁ˣ` whose scalars act through a character of
  finite order. Then there are a summand `P₁ i₀`, an irreducible supercuspidal representation
  `πu` of `GL_{r+1}(E_u)`, and its scalar character `χu`, such that:
  * through `finiteAlgebraLocalChartContinuousEquiv`, the local component of `P₁ i₀` at `p₁` is
    equivalent to `B`, and that at `p₂` to the trivial representation of `Δ₂ˣ`;
  * through `divisionSplitLocalEquiv` and `splitLocalChart`, the local component at `u` is
    equivalent to `πu`;
  * `P₁ i₀` is infinite dimensional.

  The theorem is used only in rank `r + 1 ≥ 2`: the assembly
  (`TwoPlaceAssembly`) calls it for `n > 1`, and the rank-one case of the two-place identity is
  handled directly (`TwoPlaceReduction`). The infinite dimension of `P₁ i₀` is what makes the
  division-side Hecke fibre of `P₁ i₀` finite (`TwoPlaceFibreFiniteness`).

This is the globalization step of Deligne–Kazhdan–Vignéras (*Représentations des algèbres
centrales simples p-adiques*, 1984, §B.1): a representation of the local division algebra, with
a supercuspidal representation at an auxiliary split place, occurs as a local component of an
automorphic representation of `Aˣ`.

## Proofs

*Equivalence with the local component.* The projection of `j` onto `W i` is a nonzero equivariant
map into `W i` (`starProjection_comp_intertwiner`). The uniqueness clause `D.unique` of the
factorization data then gives the equivalence.

*Infinite dimension.* The projected map is an intertwining map from an irreducible
representation and is nonzero, hence injective
(`Representation.IsIrreducible.injective_or_eq_zero`).
Its range lies in `W i`, so a finite-dimensional `W i` would make the space of `ρ` finite
dimensional.

*Transport of equivalences.* `e⁻¹` intertwines `σ ∘ f` and `τ`, since `c ∘ f = id`.

*Base summand.*
1. Choose an irreducible supercuspidal representation `πu` of `GL_{r+1}(E_u)` with scalar
   character of finite order (`JacquetLanglands.exists_finiteOrder_supercuspidal`).
2. Form the local occurrence data at `p₁`, `p₂`, `u` (`DivisionOccurrenceFactor` from
   `of_finiteOrderDivisionChart`, `trivial`, `of_splitSupercuspidal`), assemble them over
   `S = {p₁, p₂, u}` (`exists_divisionOccurrenceFactors_threePlaces`), and choose a Hecke
   character of finite order with these local components
   (`exists_character_for_divisionOccurrenceFactors`).
3. The globalization (`divisionAutomorphicGlobalization`, the proof of
   `DivisionAutomorphicGlobalizationStatement`) gives an irreducible closed invariant subspace `Pg`
   of `L²([Aˣ])` with nonzero equivariant embeddings of the three local representations.
4. The division ring structure of `A` is used only in steps 2 and 3. The unit group scheme in
   the statement of the globalization is therefore formed through the division ring structure,
   and in the rest of the module through the ring structure; the two agree up to proofs. So `Pg`
   is copied to a submodule `Pm` with the same underlying set, and its irreducibility is
   transferred through subsets (`Analysis.subset_zero_or_superset_of_irreducible`). The
   embeddings are composed with the inclusion; their nonvanishing is read off from `j x ≠ j 0`,
   and that of `Pm` from `0 ∈ Pg`.
5. `exists_summand_starProjection_injective` gives `i₀` with the projection onto `P₁ i₀` injective
   on `Pm`. `SummandFactorization.exists_equiv_of_embedding` gives the three equivalences, and
   `nonempty_equiv_comp_of_intertwining` puts them in chart coordinates.
6. At `u`, the chart of the occurrence data agrees with `splitLocalChart ∘ divisionSplitLocalEquiv`
   (`localGLEquiv_divisionSplitLocalEquiv`).
7. Infinite dimension: the supercuspidal `πu` of `GL_{r+1}`, `r ≥ 1`, is infinite dimensional
   (`GeneralLinear.not_finiteDimensional_of_isSupercuspidal`); apply
   `not_finiteDimensional_of_embedding`.
