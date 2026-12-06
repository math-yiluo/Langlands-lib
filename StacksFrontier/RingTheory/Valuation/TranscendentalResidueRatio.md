# Descending a transcendental residue ratio through an integral extension

Module `StacksFrontier.RingTheory.Valuation.TranscendentalResidueRatio`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A → B` be injective with `B` a domain integral over `A`, let `φ : B → R` be an injective ring map to a valuation ring `R`, and let `F` be a field with a map to the residue field of `R`. Suppose `u ∈ R` satisfies `φ a = u · φ b` for `a, b ∈ B` with `φ b ≠ 0`, and the residue of `u` is transcendental over `F`. `ValuationRing.exists_ratio_transcendental_residue` finds `c, c₀ ∈ A` with `φ c₀ ≠ 0` and `t ∈ R` with `φ c₀ · t = φ c` whose residue is transcendental over `F`; the new residue need not equal the old one.

The proof first multiplies to obtain a nonzero denominator in `A` (a nonzero element of `A` divisible by `b`) and a numerator `e ∈ B`, integral over `A`. A monic equation for `e` gives a polynomial relation for `u` with coefficients in `A`. Dividing by a coefficient that divides all the others in `R` (`ValuationRing.exists_dvd_forall_of_finset`: among finitely many elements of a valuation ring one divides all the others) gives a relation with one coefficient equal to `1`. If all the normalized coefficients had residues algebraic over `F`, reducing the relation would make the residue of `u` algebraic; so one of them, a ratio of two elements of `A`, has transcendental residue.

`Ideal.dvd_or_dvd_of_span_pair_mul_eq_span_singleton`: in a local domain, if `(a, b) · J = (d)` with `d ≠ 0`, then `a ∣ b` or `b ∣ a`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Valuation/TranscendentalResidueRatio.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
