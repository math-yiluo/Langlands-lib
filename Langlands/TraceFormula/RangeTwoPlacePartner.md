# The summand of `L²([GL_n])` matching a division summand of supercuspidal type

The module `Langlands.TraceFormula.RangeTwoPlacePartner` proves `rangeTwoPlacePartner`.

## Statement

In the setting of `rangeTwoPlaceCount` (with its finiteness hypotheses on the fibres of the base
summand `i₀`), let the component of `i₀` at `p₁`, transported to `Δ₁ˣ`, be equivalent to a
Jacquet–Langlands partner `τ₀` of a square-integrable supercuspidal `ρ₀`. Then there is a member
`j` of the family `P₂` of cuspidal summands of `L²([GL_n])` such that

- the component of `j` at `p₁`, read on the matrix group, is equivalent to `ρ₀`;
- the component of `j` at `p₂` is square-integrable and has a Jacquet–Langlands partner `B`
  equivalent to the component of `i₀` at `p₂` transported to `Δ₂ˣ`;
- at every finite place `p ≠ p₁, p₂` the component of `j` is equivalent to the component of `i₀`
  transported through the chart `s p` (`divisionSplitLocalEquiv`);
- the archimedean components of `j` and of `i₀` are unitarily equivalent through the charts.

## Proof

`rangeTwoPlaceCount` gives a member `j` of the split fibre of `i₀` with the first two properties,
with the characters of `i₀` at the places of `T₀ ∖ {p₁, p₂}` and, as a member of the fibre, with
the Hecke characters of `i₀` off `T₀` (through `twoPlacePullback`) and the archimedean component
of `i₀`. At a place of `T₀ ∖ {p₁, p₂}` the equality of characters gives the equivalence
(`CharacterSeparation.nonempty_equiv_of_distribution_eq`). At a place off `T₀` both components
have lines of fixed vectors and corresponding Hecke characters, and
`Hecke.nonempty_equiv_of_heckeCharacter_pullback`, with the measure-preserving chart
`twoPlaceLocalEquiv`, gives the equivalence.

## Source

Deligne–Kazhdan–Vignéras (1984), Section B.1.b–f, printed pp. 78–81; Flath (1981),
Corollary 6.4, printed pp. 398–399.
