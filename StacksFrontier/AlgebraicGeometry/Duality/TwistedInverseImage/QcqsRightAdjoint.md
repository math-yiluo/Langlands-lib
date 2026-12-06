# A compact-generation criterion for the quasi-coherent right adjoint

Module `StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QcqsRightAdjoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated morphism f : X ⟶ Y with quasi-compact target, at the locally small derived-category models, derived direct image preserves quasi-coherent cohomology, and `qcqsRestrictedDerivedPushforward` is the restriction Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y). If it preserves coproducts indexed by types in the universe of the schemes and D_QCoh(𝒪_X) is compactly generated in that size, `isLeftAdjoint_qcqsRestrictedDerivedPushforward` provides a right adjoint by Brown representability. The proof obtains a family of compact generators whose corepresentable functors preserve coproducts. The variant `isLeftAdjoint_quasiCoherentDerivedPushforward_of_isCompactlyGenerated` takes instead a supplied proof of preservation of quasi-coherent cohomology, and no hypothesis on f or Y. Neither compact generation of the source nor preservation of coproducts is proved here.

The module docstring also announces a form exhibiting the right adjoint as a triangulated functor with a triangulated adjunction; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/QcqsRightAdjoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.DerivedPushforward.exists_isTriangulated_rightAdjoint_qcqsRestrictedDerivedPushforward`, `Stacks.Duality.DerivedPushforward.exists_isTriangulated_rightAdjoint_quasiCoherentDerivedPushforward_of_isCompactlyGenerated`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
