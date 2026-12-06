# The right-adjoint comparison from monoidal pullback

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.PullbackComparisonMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Y, `Stacks.Duality.pullbackCotensorator` is the map Lf*(K₂ ⊗ᴸ K₁) → Lf*K₂ ⊗ᴸ Lf*K₁ furnished by the monoidal structure of derived pullback on quasi-coherent derived categories (at the locally small models), with swapped inputs. `quasiCoherentRightUnitor` identifies K ⊗ᴸ 𝒪_Y with K. If Rf_* preserves quasi-coherent cohomology, `projectionFormulaMap_pullbackCotensorator` identifies the geometric projection-formula map with the abstract monoidal map. If those maps are isomorphisms and Rf_* has the supplied right adjoint a, `compareWithPullback_pullbackCotensorator` identifies the map Lf*K ⊗ᴸ a(𝒪_Y) → a(K) with the abstract comparison unit. Both identifications hold by definition; neither proves invertibility of the comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
