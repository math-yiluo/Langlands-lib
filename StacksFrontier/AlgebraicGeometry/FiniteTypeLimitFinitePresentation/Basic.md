# Finite-presentation factorizations from one-affine approximation

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeLimitFinitePresentation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The two factorization theorems assume `hstep : Scheme.FiniteTypeApproximation.IsOneAffineOpenStep`, the single-affine step of Noetherian approximation, which the file does not prove.

For `f : X ⟶ S` locally of finite type, with X quasi-compact and quasi-separated and S quasi-separated, `exists_qcqs_finitePresentation_isClosedImmersion_of_isOneAffineOpenStep` factors f as a closed immersion `X ⟶ X'` followed by a morphism of finite presentation `X' ⟶ S`, with X' quasi-compact and quasi-separated. It feeds the immersion that the one-affine step provides into the passage from an immersion to a closed immersion that keeps these two properties.

For a closed immersion `j : X ⟶ Y` with Y quasi-compact and quasi-separated, `properStageSituation` packages the inverse system of the finite-presentation closed subschemes of Y containing X, with limit X, as a `DescentSituation` whose base stage is Y; the instance `isDirected_finitePresentationSubscheme` makes the index directed. For `p : Y ⟶ S`, `properStageCone_app_comp_properStageStructure_app` says that each projection from X followed by the structure morphism of its stage over S is `j ≫ p`.

For f separated, quasi-compact and locally of finite type, with S quasi-compact and quasi-separated, `exists_isSeparated_finitePresentation_isClosedImmersion_of_isOneAffineOpenStep` factors f as a closed immersion followed by a separated morphism of finite presentation. It applies the first result and then the library's eventual separatedness for descent situations to this system: the composite at the base stage is f, which is separated, so some stage is separated over S.

The limit presentation of Tag 09ZQ announced in the module docstring is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeLimitFinitePresentation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_finitePresentation_isLimit_of_isOneAffineOpenStep`, `AlgebraicGeometry.exists_isLimit_finitePresentation_isClosedImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
