# Extending degree-one maps from a symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.SymLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `E` and a sheaf graded algebra `B` on a scheme `S`, `symLift` extends a module map `v : E ⟶ B₁` to a graded algebra map `Sym(E) ⟶ B`. The unital map `symLiftUnitalHom` comes from the universal property, since commutativity of `B` gives pairwise commutation of the images (`pairwiseCommutes_of_sheafGradedAlgebra`). The identity `symmetricAlgebraGen_comp_symLift_app_one` gives back `v` on generators, and `symLift_app_one_symmetricAlgebraGen` expresses it on sections of any open. The module docstring also lists uniqueness of this extension, which is not proved in the file.

Given a graded power map from `B` for a morphism `f`, `GradedPowerMap.precomp` composes each component with that of a graded algebra map `A ⟶ B`. Both maps preserve multiplication, and `GradedPowerMap.precomp_L` records that the underlying invertible module does not change.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/SymLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.precomp_value`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.precomp_ψ`, `Stacks.QuasiProjectiveCompactification.symLift_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
