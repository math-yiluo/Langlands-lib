# Lifting finitely many affine sections through a finite type module

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.FiniteTypeLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be quasi-compact and quasi-separated, `F` a quasi-coherent module, and `σₖ ∈ Γ(Vₖ,F)` a finite family of sections over affine opens, not necessarily a cover. Then `exists_isFiniteType_hom_lift` gives a quasi-coherent finite type module `E`, a map `u : E ⟶ F`, and sections of `E` over the same opens mapping to the specified sections. Each section lifts through a finite type quasi-coherent submodule; filteredness gives a common such submodule for the finite family. The conclusion only requires a morphism `u`, although the proof takes an inclusion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/FiniteTypeLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
