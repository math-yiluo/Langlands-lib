# Double-line invariants and their quadratic expansions

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CaseTwoInvariant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HasDoubleLineRelation B w` records a generating triple `w₁, w₂, w₃` of `𝔪` with `w₃² = w₁F`, `F ∈ 𝔪²`. `HasDoubleLineRelationUnit B w` asks instead for `F ≡ u w₂²` modulo `(w₁, w₃)𝔪` for a unit `u`. Their `exists_sum` lemmas expand `F` as a quadratic expression `Σ fₚᵩ wₚwᵩ` in the generators, with a unit `w₂²`-coefficient in the stronger case. This expansion uses the products of the generators of `𝔪` (`exists_eq_sum_of_mem_sq`), and for the congruence separately expands the terms with factors `w₁` and `w₃`. The stronger invariant implies the weaker one (`HasDoubleLineRelationUnit.hasDoubleLineRelation`).

Two local lemmas control coefficients. `mem_maximalIdeal_of_sq_eq_mul`: in a two-dimensional Noetherian local ring that is not regular, `w₃² = w₁Φ` for generators `w₁, w₂, w₃` forces `Φ ∈ 𝔪`, since otherwise `𝔪 = (w₂, w₃)`. `exists_add_mul_sq_mem_of_not_isCaseOne`: in a local ring not in case I, `w₃² = w₁(c₁w₁ + c₂w₂ + c₃w₃)` for generators gives `c₂ ∈ 𝔪` and some `μ` with `c₁ + μ² ∈ 𝔪` and `c₃ + 2μ ∈ 𝔪`, because the residue form of the relation must be a scalar times a square. The module docstring states this lemma for a singular two-dimensional ring and with the completed-square relation as its conclusion; the lemma has neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CaseTwoInvariant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 10 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_hasDoubleLineRelation_of_sq_eq_mul`, `AlgebraicGeometry.false_of_irrationalPoint`, `AlgebraicGeometry.hasDoubleLineRelationUnit_of_rationalPoint`, `AlgebraicGeometry.isRegularLocalRing_of_span_triple_of_mem_sq`, `AlgebraicGeometry.span_range_add_mul_eq`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
