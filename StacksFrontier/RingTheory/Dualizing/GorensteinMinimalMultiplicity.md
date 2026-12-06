# Multiplicity bound for a two-dimensional Gorenstein local ring

Module `StacksFrontier.RingTheory.Dualizing.GorensteinMinimalMultiplicity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `(R, 𝔪)` be a Noetherian Gorenstein local ring of Krull dimension two, and `e` a natural number with `ℓ(R/𝔪ⁿ⁺¹) = ℓ(R/𝔪ⁿ) + (n e + 1)` for every `n` (lengths in `ℕ∞`). Then `e ≤ 2`.

- `IsGorensteinLocalRing.le_two_of_length_quotient_pow_succ_of_infinite`: the statement when the residue field is infinite.
- `IsGorensteinLocalRing.le_two_of_length_quotient_pow_succ`: the statement in general.

With infinite residue field, `R` is Cohen–Macaulay, and two successive slices by nonzerodivisors `a`, `b` with `(𝔪ⁿ⁺¹ : a) = 𝔪ⁿ` for large `n` give an Artinian Gorenstein quotient `C` of length `e`. Each slice lowers `ℓ(· / 𝔪²)` by at most one and `ℓ(R/𝔪²) = e + 2`, so `𝔪_C² = 0`; then `𝔪_C` is principal and `e ≤ 2`. In general the proof passes to a flat Noetherian local extension with infinite residue field whose closed fibre is a field; it is Gorenstein, of dimension two, and has the same lengths `ℓ(· / 𝔪ⁿ)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/GorensteinMinimalMultiplicity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.le_of_length_quotient_le`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
