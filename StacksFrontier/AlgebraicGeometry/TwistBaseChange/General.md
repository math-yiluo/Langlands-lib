# Twisting sheaves agree under restriction to smaller affine opens

Module `StacksFrontier.AlgebraicGeometry.TwistBaseChange.General`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒜 be a quasi-coherent graded algebra over a scheme S and U ⊆ V affine opens of S, not necessarily a basic open inclusion. `isIso_twistMap_res_of_le_opens`: the comparison map `twistMap` on the n-th twisting sheaf for the morphism of Proj induced by the restriction Γ(V, 𝒜) → Γ(U, 𝒜) is an isomorphism, for every n ∈ ℤ; `isIso_projMapData_twistMap_res_of_le_opens` states the same for the bundled data `projMapData`.

The proof feeds three inputs to the imported criterion `isIso_twistMap_of_inputs`. The induced morphism is an open immersion (`isOpenImmersion_mapHom_of_mapHomOfTop`, from the imported facts that it is defined on all of Proj and that the everywhere-defined morphism is an open immersion). At each point there is a section f over V whose basic open W lies in U and whose image does not vanish at the point (`exists_str_notMem`); W is then a basic open of both U and V, so Γ(W, 𝒜) is a localization of both rings. Through W, the fibre comparison is injective (`injective_twistFibreMap_of_eq`, `injective_twistFibreMap_res`, using `exists_comap_eq_of_isLocalizationAway`, `fibreMap_comp` and `injective_fibreMap_of_injective_comp`), and homogeneous fractions lift (`exists_fraction_lift_of_eq`, `fractionLift_res`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistBaseChange/General.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
