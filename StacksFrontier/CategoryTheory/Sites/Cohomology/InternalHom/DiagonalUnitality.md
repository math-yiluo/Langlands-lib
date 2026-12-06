# The structure sheaf unit on the right of a tensor complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DiagonalUnitality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site whose topology admits sheafification of abelian groups and satisfies `WEqualsLocallyBijective`, with the sheaf tensor product additive in each variable and the tensor bicomplex of any two complexes existing. For a complex A of module sheaves, `diagonalTensorUnit` is the diagonal morphism of Stacks 0A93 at the structure sheaf placed in degree zero, A → SheafHom(O[0], Tot(A ⊗ O[0])), followed by evaluation at the unit section; it is a morphism A → Tot(A ⊗ O[0]), and `diagonalTensorUnit_apply` says that it sends a local section x to x⊗1. The instance `isIso_diagonalTensorUnit` says that it is an isomorphism of complexes.

The proof compares each component with `unitRightComponent`, the inverse of the right unit isomorphism of the sheaf tensor product followed by the inclusion of the summand of bidegree (n, 0) (`diagonalTensorUnit_f`). That inclusion is an isomorphism because the other summands vanish (`isIso_ιMapBifunctor_structureSheafComplex`), so every component is an isomorphism.

The module docstring also announces a computation of the diagonal at an arbitrary complex receiving a morphism from O[0]; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DiagonalUnitality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 15 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.diagonalMap_comp_homMap_comp_homMap_comp_structureSheafHomEvaluation`, `AlgebraicGeometry.RingedSite.diagonalMap_comp_homMap_comp_structureSheafHomEvaluation`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
