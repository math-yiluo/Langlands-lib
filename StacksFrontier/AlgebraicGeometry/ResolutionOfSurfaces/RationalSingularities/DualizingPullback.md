# Adjunction for pullback from an affine base and global sections

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.DualizingPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the modification f : X → Spec A in a `RationalSingularitySituation`, `globalSectionsAdjunction` composes the affine adjunction `~ ⊣ Γ` with the pullback–pushforward adjunction. Its left adjoint is M ↦ f^*M̃; its right adjoint takes global sections of f_*F over Spec A. `globalSectionsModuleIso` identifies the latter with Γ(X, F) as an A-module via f; it is the identity isomorphism, the two modules being equal by definition. The module docstring also announces the trace isomorphism, the canonical map f^*ω_A → ω_X of Tag 0BBU and results about that map, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/DualizingPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalSingularitySituation.dualizingPullbackMap`, `AlgebraicGeometry.RationalSingularitySituation.dualizingPullbackMap_eq`, `AlgebraicGeometry.RationalSingularitySituation.dualizingPullbackMap_eq_homEquiv_symm`, `AlgebraicGeometry.RationalSingularitySituation.epi_dualizingPullbackMap_of_epi_counit`, `AlgebraicGeometry.RationalSingularitySituation.globalSections_dualizingPullbackMap_split`, `AlgebraicGeometry.RationalSingularitySituation.isIso_traceInvHom`, `AlgebraicGeometry.RationalSingularitySituation.surjective_appTop_dualizingPullbackMap`, `AlgebraicGeometry.RationalSingularitySituation.traceInvHom`, `AlgebraicGeometry.RationalSingularitySituation.traceIso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
