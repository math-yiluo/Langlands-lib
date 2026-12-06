# Tensoring admissible short exact sequences of differential graded bimodules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAdmissible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K → L → M` be an admissible short exact sequence of differential graded `(A,B)`-bimodules over a commutative base ring, with graded bimodule splittings, and let `X` be a right differential graded `A`-module. The theorem `DifferentialGraded.Bimodule.tensorIsAdmissibleShortExact` states that `X ⊗_A K → X ⊗_A L → X ⊗_A M` is admissible short exact as a sequence of right differential graded `B`-modules. The algebras and modules lie in the universe of the base ring.

The structure `CompatibleSplittings` specifies a retraction and section whose induced maps decompose the middle term. The theorem `nonempty_compatibleSplittings` corrects an arbitrary section by subtracting its component in the first term. The formula `GradedHom.map_leftActionTotal` extends left-linearity of a graded map from homogeneous elements to the total action. The splittings need not commute with differentials: they are tensored using the graded tensor constructions, and the identities among the resulting maps are checked on pure tensors. Their decomposition is `tensorDecomposition`, which gives the admissible short exact sequence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAdmissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.tensorGradedHom_comp_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
