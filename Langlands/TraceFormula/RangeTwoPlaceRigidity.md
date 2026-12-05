# Two division summands of the same supercuspidal type coincide

The module `Langlands.TraceFormula.RangeTwoPlaceRigidity` proves `rangeTwoPlaceRigidity` and
`ArchimedeanUnitary.UnitarilyEquivalent.of_common` (two representations unitarily equivalent to a
third are unitarily equivalent to each other).

## Statement

In the setting of `rangeTwoPlaceCount`, let `i₀`, `i₁` be two members of the family `P₁` with
lines of fixed vectors off `T₀` and the same Hecke characters off `T₀`, both fibres finite and
the split fibres with at most one element, and assume strong multiplicity one for the split
family (`hsmo`, the clause of `GeneralLinearCuspidalTestSpectralExpansionStatement`). If the
components of `i₀`, `i₁` at `p₁`, transported to `Δ₁ˣ`, are equivalent to Jacquet–Langlands
partners `τ₀`, `τ₁` of square-integrable supercuspidal representations `ρ₀`, `ρ₁`, then
`i₁ = i₀`.

## Proof

1. `rangeTwoPlaceCount` for `i₀` and for `i₁` gives members `a₀`, `a₁` of the split family with
   the Hecke characters of `i₀`, `i₁` off `T₀`, components `ρ₀`, `ρ₁` at `p₁`, the characters of
   `i₀`, `i₁` at the places of `T₀ \ {p₁, p₂}`, and archimedean components unitarily equivalent
   to those of `i₀`, `i₁`.
2. The Hecke characters of `a₀` and `a₁` off `T₀` agree, so `a₁ = a₀` by
   `eq_of_heckeCharacter_eq`.
3. Hence `ρ₁ ≃ ρ₀`, `τ₁` is a partner of `ρ₀` (`IsJacquetLanglandsPair.of_equiv`), and
   `τ₁ ≃ τ₀` by the uniqueness clause of the local correspondence.
4. `i₁` therefore lies in the division fibre of `i₀` (Hecke characters, and archimedean component
   by `UnitarilyEquivalent.of_common`), has the characters of `i₀` at the places of
   `T₀ \ {p₁, p₂}` (both equal to those of `a₀`), and has component `τ₀` at `p₁`; the first
   conclusion of `rangeTwoPlaceCount` for `i₀` gives `i₁ = i₀`.
