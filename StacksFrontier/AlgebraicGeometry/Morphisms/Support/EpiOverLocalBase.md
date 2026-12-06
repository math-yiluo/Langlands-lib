# Detecting zero modules and epimorphisms on the closed fibre

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.EpiOverLocalBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Spec A` be universally closed, with A a local ring. Suppose a morphism to the source has image exactly the closed fibre. A module of finite type on X vanishes if its pullback along that morphism vanishes (`isZero_of_isZero_pullback_of_range_eq_fibre`). Otherwise its closed support has nonempty closed image in the local spectrum, hence meets the closed point, contradicting the support comparison for pullback.

For a map of modules with finite-type target, apply this criterion to its cokernel. Pullback preserves cokernels, so being an epimorphism after pullback implies being an epimorphism originally (`epi_of_epi_pullback_of_range_eq_fibre`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/EpiOverLocalBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
