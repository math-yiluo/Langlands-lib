# Projection and right-adjoint comparisons under dualizability hypotheses

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.PullbackComparisonUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the locally small quasi-coherent derived categories, `isTriangulated_quasiCoherentDerivedPullback'` gives triangulatedness of Lf^* with its shift structure as left adjoint of Rf_*, assuming that Rf_* preserves quasi-coherent cohomology.

For a quasi-compact quasi-separated f with quasi-compact quasi-separated target, `isIso_projectionFormulaMap_pullbackCotensorator_of_hasRightDual` gives invertibility of the derived projection formula for the chosen pullback cotensorator, assuming every compact object on the target has a right dual. The proof extends the dualizable-object projection formula across compact generators, using the exactness and coproduct properties of the functors.

The theorem `isIso_compareWithPullback_of_hasRightDual` similarly proves invertibility of Lf^*K ⊗ᴸ a(𝒪_Y) → a(K). Besides dualizability it takes projection-formula invertibility, an adjunction Rf_* ⊣ a, and preservation of coproducts by a. For perfect proper f between Noetherian schemes, `isIso_compareWithPullback_of_perfect_of_isProper_of_hasRightDual` discharges the coproduct-preservation input for a. Its statement still carries the dualizability and projection-formula inputs and the adjunction. The unconditional geometric endpoints announced in the module docstring are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 4 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Duality.compareWithPullbackIso`, `Stacks.Duality.compareWithPullbackIso_hom`, `Stacks.Duality.isIso_compareWithPullback_of_perfect_of_isProper`, `Stacks.Duality.isIso_compareWithPullback_twistedInverseImage`, `Stacks.Duality.isIso_projectionFormulaMap_pullbackCotensorator`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
