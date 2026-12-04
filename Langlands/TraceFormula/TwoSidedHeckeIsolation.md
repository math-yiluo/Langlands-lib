# Isolation of a Hecke class in an identity of two character expansions

The module `Langlands.TraceFormula.TwoSidedHeckeIsolation` (namespace `Langlands.TraceFormula`)
proves a two-sided form of the Library's `boundedCharacterSeparation`. It applies when two spectral
expansions, one for each side of a trace identity, are written in terms of Hecke characters at
a common set of places.

## Declaration

`hasSum_fibre_eq_of_hasSum_eq`. The data are:

- index types `I`, `J`, a set of places `W`, and complex algebras `H x` for `x ∈ W` (in
  applications, spherical Hecke algebras);
- characters `χ i x : H x →ₐ[ℂ] ℂ` for `i ∈ I` and `χ' j x` for `j ∈ J`;
- summable complex families `a : I → ℂ` and `b : J → ℂ`.

The hypotheses are:

- **bound:** for each `x` and `h ∈ H x`, there is a real `C` bounding `‖χ i x h‖` for all `i` and
  `‖χ' j x h‖` for all `j`;
- **conjugation:** for each `x` and `h`, there is one `h' ∈ H x` with `χ i x h' = conj (χ i x h)`
  for all `i` and `χ' j x h' = conj (χ' j x h)` for all `j`;
- **identity:** for every finite `T ⊆ W` and every family `h x ∈ H x`, the families
  `i ↦ a i · ∏_{x ∈ T} χ i x (h x)` and `j ↦ b j · ∏_{x ∈ T} χ' j x (h x)` have the same sum.

Conclusion: for every `j₀ ∈ J`, the restriction of `a` to `{i | ∀ x, χ i x = χ' j₀ x}` and the
restriction of `b` to `{j | ∀ x, χ' j x = χ' j₀ x}` have the same sum.

## Proof

Combine the two families on `I ⊕ J`: the characters `Sum.elim χ χ'` and the coefficients
`Sum.elim a (-b)`. The combined coefficients are summable, and the bound and conjugation
hypotheses hold for the combined family. For every finite `T` and every `h`, the weighted product
sum is the difference of the two given sums (`HasSum.sum`), hence `0`.
`boundedCharacterSeparation` then shows that the combined coefficients sum to `0` on the fibre of
`inr j₀`. This fibre is the disjoint union of the two fibres in the conclusion
(`Equiv.subtypeSum`). The restrictions of `a` and `b` to subtypes are summable (`Summable.subtype`).
By uniqueness of sums, the difference of their sums is `0`.
