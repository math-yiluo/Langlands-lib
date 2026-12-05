# Transfer to `GL_n` of a closed irreducible summand of the supercuspidal division class

The module `Langlands.TraceFormula.SupercuspidalInverseTransferSummand` proves
`exists_globalTransfer_of_isSupercuspidalDivisionSummand`.

## Statement

In the setting of `eq_of_isSupercuspidalDivisionSummand` (the data of the normalized range
comparison, the spectral expansions with factorization data, strong multiplicity one,
`DivisionOutsideComponentsPlaceLevelStatement`, the supercuspidal coefficient trace relation and
the local correspondence), every closed irreducible subrepresentation `T` of the canonical
quotient `L²` of the unit group of `A` in the class `IsSupercuspidalDivisionSummand A r p₁` is in
the global transfer relation `IsDivisionAlgebraGlobalTransfer` with a presentation, satisfying
`IsSupercuspidalTransferSource`, of a cuspidal realization of `GL_{r+1}` with unitary central
character and band unitary form.

## Proof

1. `T` projects injectively onto a member `P₁ i₀` of the Hilbert sum
   (`exists_summand_starProjection_injective`). The member, as a subrepresentation, is in the
   class and has common finite constituents with `T` at every finite place
   (`isSupercuspidalDivisionSummand_member`, `exists_common_isFiniteConstituent`), so
   `eq_of_isSupercuspidalDivisionSummand` gives `T = P₁ i₀`.
2. `exists_supercuspidalPartner_member` gives the supercuspidal square-integrable `ρ` whose
   partner is the component of `P₁ i₀` at `p₁`.
3. With `T₀` the exceptional set of `P₁ i₀` together with `p₁` and `p₂`, the division fibre is
   finite (`finite_twoPlaceDivisionFibre_of_placeLevel`) and the split fibre has at most one
   element (`subsingleton_twoPlaceSplitFibre`); `rangeTwoPlacePartner` gives the matching cuspidal
   summand `P₂ j`.
4. `exists_globalTransfer_of_member` assembles the transfer relation.
