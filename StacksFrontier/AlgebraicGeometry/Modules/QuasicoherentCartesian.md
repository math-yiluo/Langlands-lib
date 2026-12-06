# Cartesian restriction for quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentCartesian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent 𝒪_X-module F and affine opens U ⊆ V, `bijective_restrictionBaseChange_of_isQuasicoherent` proves that the presheaf base-change map

Γ(U, 𝒪_X) ⊗_{Γ(V, 𝒪_X)} Γ(V, F) ⟶ Γ(U, F)

is bijective. The map and the linear comparison from the affine restriction base-change theorem agree on pure tensors by the definition of scalar extension; they therefore agree everywhere. `isIso_restrictionBaseChange_of_isQuasicoherent` converts bijectivity into a categorical isomorphism of modules. No assertion is made for nonaffine pairs.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentCartesian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
