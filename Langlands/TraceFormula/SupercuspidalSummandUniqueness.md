# Uniqueness of a summand of supercuspidal type in a Hilbert sum

The module `Langlands.TraceFormula.SupercuspidalSummandUniqueness` proves
`SummandFactorization.heckeCharacter_eq_of_equiv` and `eq_of_supercuspidal_summand`.

## Declarations

- `SummandFactorization.heckeCharacter_eq_of_equiv`: if two summands with factorization data
  have equivalent components at a finite place `p`, each with a line of vectors fixed by the
  subgroup `U p`, then their Hecke characters at `p` are equal. The equivalence intertwines the
  actions of the Hecke algebra on the fixed vectors (`Hecke.cornerAction_equiv`), and on a line
  each action is multiplication by the character.
- `eq_of_supercuspidal_summand`. Setting: a number field `E`, a central division algebra `A`
  over `E` of dimension `n²`, `n = r + 1`, division at two distinct finite places `p₁`, `p₂` with
  local models `Δ₁`, `Δ₂` and charts `t₁`, `t₂`; the data of the normalized range comparison
  (subgroups `U'`, charts `s`, `sInf`, constant `c > 0`, box clause and comparison clause); a
  family `P₂` of irreducible cuspidal summands of `L²([GL_n])` with trace expansion, strong
  multiplicity one (`hsmo`) and factorization data `D₂`; a Hilbert sum decomposition `P₁` of
  `L²([G'])` into irreducible summands with trace expansion and factorization data `D₁`. Let
  `i₀`, `i₁` be members of `P₁` whose components are equivalent at every finite place outside a
  finite set `S`, and whose components at `p₁`, transported to `Δ₁ˣ` by the chart, are
  equivalent to Jacquet–Langlands partners `τ₀`, `τ₁` of square-integrable supercuspidal
  representations `ρ₀`, `ρ₁` of `GL_n(E_{p₁})`. Assuming
  `DivisionOutsideComponentsPlaceLevelStatement`,
  `SupercuspidalCoefficientDivisionMatchingTraceStatement`, `JacquetLanglandsCharZeroStatement`,
  local genericity of cuspidal summands and the archimedean statements, `i₁ = i₀`.

## Proof

Let `T₀` be the union of `S`, the finite sets outside which the components of `i₀` and `i₁` have
lines of fixed vectors, and `{p₁, p₂}`. Both `i₀` and `i₁` have lines of fixed vectors off
`T₀`, and their Hecke characters off `T₀` agree by
`SummandFactorization.heckeCharacter_eq_of_equiv`. The division fibres of `i₀` and `i₁` are
finite (`finite_twoPlaceDivisionFibre_of_placeLevel`) and the split fibres have at most one
element (`subsingleton_twoPlaceSplitFibre`). `rangeTwoPlaceRigidity` then gives `i₁ = i₀`.
