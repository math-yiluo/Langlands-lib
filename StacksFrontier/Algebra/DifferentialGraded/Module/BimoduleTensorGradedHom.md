# Tensoring a graded homomorphism of DG bimodules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorGradedHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be DG algebras over a commutative ring R, with carriers and modules in the universe of R. Let s : N ⟶ N′ be a graded (A,B)-bimodule homomorphism, preserving degrees and both actions but not required to commute with the differentials, and let M be a right DG A-module. The map `DifferentialGraded.Bimodule.tensorGradedHomOfBimodule` is a graded right B-module map M ⊗_A N ⟶ M ⊗_A N′. The theorem `tensorGradedHomOfBimodule_pure` computes its value x ⊗ y ↦ x ⊗ s(y).

The DG tensor universal property alone does not apply, because it requires a differential compatibility that s need not satisfy. Instead `gradedPairHom` gives the homogeneous map y ↦ x ⊗ s(y) for each homogeneous x. It is right B-linear, and the balancing condition together with left A-linearity of s gives a degree-zero homogeneous map `tensorGradedCurry` from M into the internal Hom from N to M ⊗_A N′. The all-degrees tensor–Hom identification, applied in degree zero, turns this into the required map. The module docstring also announces that tensoring a homomorphism of bimodules and then forgetting the differential agrees with this construction; that statement is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorGradedHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.tensorGradedHomOfBimodule_toGradedHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
