# Covering opens under reindexing and pullback of graded sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.RelativeProjMorphismClauseThree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `ϕ : A → B` be a graded ring map, `ψ` graded section data for A and an invertible L on T, and `χ` data for B and an invertible M on T′. Given `j : T′ → T` and `M ≃ j^*L`, assume that the values of `χ ∘ ϕ` on all homogeneous elements become the pullbacks of the values of `ψ` under the induced power isomorphisms.

`coveringOpen_comap_eq_preimage_of_iso` identifies `U(χ ∘ ϕ)` with `j⁻¹U(ψ)`: the module isomorphism preserves the nonvanishing opens, and pullback sends each to its inverse image. `coveringOpen_comap_eq_preimage` applies this to the graded restriction map `A(V) → A(Z)` for nested base opens `Z ⊆ V`. That specialization does not require the base opens to be affine. The equality is for the reindexed datum, not for all sections of `χ`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjMorphismClauseThree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjFromSections.coveringOpen_comap_inf_eq`, `Stacks.AlgebraicGeometry.RelativeProjFromSections.resLE_relativeChart_eq_of_refinement`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
