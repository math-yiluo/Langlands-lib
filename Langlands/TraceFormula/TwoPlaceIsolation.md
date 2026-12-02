# Isolation of the two ramified places in the comparison of a division algebra with `GL_n`

Module: `Langlands.TraceFormula.TwoPlaceIsolation`.

Setting: as in `Langlands.TraceFormula.TwoPlaceFibreIdentity`. The fibre identity holds for all
test functions at the places of a finite set `T₀ ∋ p₁, p₂, u` (`u ≠ p₁, p₂`). This module lets
the tests vary at the places of `T₀` other than `p₁`, `p₂`, `u`, and lets the test at `u` run over
the translates of one fixed test by scalar matrices. Linear independence of characters then
separates the summands by their local characters at those places and by their central characters
at `u`. What remains is an identity of finite sums of products of characters at `p₁`, `p₂`, `u`.

## General facts

* `distribution_pullback_comp_symm e μG μH he ρ hρ f`: for a measure-preserving topological group
  isomorphism `e : G ≃ H` and an admissible representation `ρ` of `G`, the character of `ρ` at the
  pullback of a test function `f` on `H` is the character of `ρ ∘ e⁻¹` at `f`
  (`Character.distribution_eq_of_equivariant` and `Character.distribution_pullback`).
* `exists_scalarCharacter g hg ρ hρ hirr`: a monoid homomorphism `g : Z → G` with central image
  acts on an irreducible admissible representation through a character `Z → ℂ` (Schur's lemma,
  `admissibleSchur_centralCharacter`).

## Local data

* `splitLocalScalar E n u`: the scalar matrices of `GL_n(E_u)` as elements of the local points of
  the group scheme; `splitLocalScalar_commute`, their centrality.
* `splitLocalCentral ρ hρ hirr : (E_u)ˣ →* ℂ`: the character by which the scalar matrices act on
  an irreducible admissible representation `ρ` of `GL_n(E_u)`, with `splitLocalCentral_spec`.
* `isolationPlaces T₀ p₁ p₂ u = T₀ \ {p₁, p₂, u}` and the membership lemmas
  `ne_left_of_mem_isolationPlaces`, `ne_right_of_mem_isolationPlaces`,
  `ne_aux_of_mem_isolationPlaces`.
* `splitTestFamily n P p₁ p₂ u x φu z f₂₁ f₂₂`: the family of test functions on the local groups
  of `GL_n` equal to `x p` at `p ∈ P`, to the left translate of `φu` by the scalar matrix `z` at
  `u`, to `f₂₁`, `f₂₂` at `p₁`, `p₂`, and to `0` elsewhere (lemmas `_left`, `_right`, `_aux`,
  `_of_mem`).
* `divisionTestFamily A n s fs₂ f₁₁ f₁₂`: the family of test functions on the local groups of
  `G'` equal to `f₁₁`, `f₁₂` at `p₁`, `p₂` and to the pullback of `fs₂ p` along
  `divisionSplitLocalEquiv` (through the chart `s p`) at the other places (lemmas `_left`,
  `_right`, `_of_ne`).
* `divisionPlaceLabel s p h₁ h₂ ρ hρ` and `divisionPlaceCentral s u h₁ h₂ ρ hρ hirr`: the
  character on `GL_n(E_p)` and the central character on `(E_u)ˣ` of a representation of `G'(E_p)`,
  resp. `G'(E_u)`, transported through the chart.

## The isolation theorem

`twoPlaceIsolation`: let `K₁`, `K₂` be finite types indexing summands `D₁ (ι₁ k)` of `L²([G'])`
and `D₂ (ι₂ k)` of `L²([GL_n])` with factorization data. Suppose that for all tests `x p` at the
places `p ∈ isolationPlaces T₀ p₁ p₂ u` and all `z ∈ (E_u)ˣ`

`∑_{k ∈ K₁} ∏_{p ∈ T₀} Θ_{(D₁ (ι₁ k)).ρ p}(divisionTestFamily … p) =
  ∑_{k ∈ K₂} ∏_{p ∈ T₀} Θ_{(D₂ (ι₂ k)).ρ p}(splitTestFamily … p)`

(hypothesis `hfib`). Then for every `k₀ ∈ K₁`, the sum of
`Θ_{p₁}(f₁₁) · Θ_{p₂}(f₁₂) · Θ_u(φu)` over the `k ∈ K₁` and the sum of
`Θ_{p₁}(f₂₁) · Θ_{p₂}(f₂₂) · Θ_u(φu)` over the `k ∈ K₂` agree, both sums being restricted to the
indices whose characters at the places of `isolationPlaces T₀ p₁ p₂ u` (through the charts on
the `G'` side) and whose central characters at `u` are those of `k₀`. The characters at `u` on the
`G'` side are taken in matrix coordinates, through `divisionSplitLocalEquiv`.

### Proof

Split the product over `T₀` as the factors at `p₁`, `p₂`, `u` times the product over
`isolationPlaces`. Evaluate the factors.

* At `p₁`, `p₂`, the families give `f₁₁`, `f₁₂` and `f₂₁`, `f₂₂`.
* At `u`, the character of the translate of `φu` by the scalar `z` is the central character at
  `z` times the character at `φu` (`BaseChange.distribution_leftTranslate_of_scalar`). On the `G'`
  side this is first transported to matrix coordinates by `distribution_pullback_comp_symm` and
  `measurePreserving_divisionSplitLocalEquiv`.
* At the places of `isolationPlaces`, the factors are the characters `divisionPlaceLabel` and
  `Character.distribution` at `x p`.

The resulting identity has the form of `sum_twoFamilyLabelFibre_eq` (module
`ProductCharacterIsolation`). The labels are the characters as functions of the tests. These are
linearly independent across the two families by
`Character.linearIndependent_range_distribution_sum` (module `RangeLinearIndependence`), applied
to the representations of `G'(E_p)` in matrix coordinates and the representations of `GL_n(E_p)`.
The central labels are the central characters at `u`. The conclusion of
`sum_twoFamilyLabelFibre_eq` at `k₀` is the claimed identity.
