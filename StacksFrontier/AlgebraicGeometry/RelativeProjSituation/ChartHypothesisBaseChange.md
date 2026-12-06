# Standard-open base change for graded section rings

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.ChartHypothesisBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : S′ → S` be a morphism between bases of relative Proj situations and let `Φ : g^*𝒜 → 𝒜′` be a unital graded algebra morphism that is an isomorphism in all nonnegative degrees. For affine opens `W ⊆ S`, `W′ ⊆ g⁻¹W`, write `R, R′` for the respective structure sheaf section rings and `A, B` for the graded algebra section rings. The theorem `isBaseChange_pieceMap_gradedBaseChange` identifies `B_n` with `B₀ ⊗_{A₀} A_n` via the degree-n section map. The supplied `A₀`-algebra structure on `B₀` must agree with the degree-zero graded section map, both in `B₀` and after inclusion into B.

The linear equivalence `gradePieceLinearEquiv` identifies sections of each homogeneous sheaf with the corresponding summand of the graded ring, using the inclusion and projection of the direct sum. With these identifications, one starts from base change over `R → R′` and uses the pushout `B₀ ≅ R′ ⊗_R A₀` to change base rings; `isBaseChange_pieceMap_of_isPushout` implements this with the compatible scalar actions. Then `isBaseChangeOnCharts_gradedBaseChange` gives the Cartesian square over `Spec (B₀) → Spec (A₀)` for each positive-degree homogeneous element of A and its image in B, by localization of the degreewise base change. It makes no separate assumption that the graded section map is surjective.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartHypothesisBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
