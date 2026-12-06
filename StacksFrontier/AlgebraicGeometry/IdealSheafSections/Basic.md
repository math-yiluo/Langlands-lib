# Sections of a sheaf kernel

Module `StacksFrontier.AlgebraicGeometry.IdealSheafSections.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism g : N ⟶ P of sheaves of modules on a ringed site, suppose its kernel exists and evaluation at an object X preserves the kernel diagram. `exists_section_of_app_eq_zero` then lifts any section y of N over X killed by g to a section of `kernel g` over X, with image y. Evaluation preserves zero morphisms (the instance `evaluation_preservesZeroMorphisms`) and identifies the evaluated kernel with the ordinary module kernel, in which the pair (y, g(y) = 0) provides the lift.

For a morphism of schemes k : Z ⟶ U, applying this to the structure-sheaf map 𝒪_U ⟶ k_* 𝒪_Z gives `exists_idealSheaf_section`: a section over an open W of U killed by that map lifts to a section over W of the ideal sheaf `Stacks.ClosedImmersion.idealSheaf`, the kernel of that map. The theorem needs no closed-immersion hypothesis and states existence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealSheafSections/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
