# Finite-type quasi-coherent subsheaves generated from global sections

Module `StacksFrontier.AlgebraicGeometry.AffineSubsheaf.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-coherent F on X and a set A of global sections, `spanRestrictFamily` spans their restrictions on each affine open. `isCompatible_spanRestrictFamily` uses composition of restrictions to obtain compatibility along affine inclusions, giving `spanRestrictSubsheaf` with these affine sections (`obj_spanRestrictSubsheaf`) and quasi-coherence (`isQuasicoherent_spanRestrictSubsheaf`). For finite A, `isFiniteType_spanRestrictSubsheaf` uses finiteness of the span on all affine opens. If the spans are all of the section modules on the affine opens in W, `obj_spanRestrictSubsheaf_eq_top` holds on every open in W, because a section of the subsheaf over an open is by definition one whose restrictions to the affine opens below lie in the family.

For affine X and quasi-compact `W ⊆ X`, `exists_isFiniteType_submodule_eq_top_on`, the affine case of Stacks Tag 01PF, assumes that the sections on every affine open in W form a finite module. `Tag01PFAffine.exists_finite_spanning_subset` gives finitely many global sections whose restrictions generate there. Their span subsheaf is quasi-coherent and of finite type and agrees with F throughout W. The variant assuming instead that F is of finite type near the points of W, which the docstrings mention, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineSubsheaf/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Tag01PFAffineSubsheaf.exists_isFiniteType_submodule_eq_top_on_of_generatingSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
