# Integrality of a residue value regular along specializations

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.ResidueFunctionIntegral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Spec R` universally closed, `isIntegralElem_residue_of_forall_specializes` shows that an element γ of the residue field κ(y) is integral over R if, for every specialization y ⤳ x, γ is the image of an element of 𝒪_{X,x} under 𝒪_{X,x} → 𝒪_{X,y} → κ(y). The map from R is `residueAlgebraMap`, through the stalk of Spec R at f(y) and the stalk at y.

The proof tests integrality in the valuation subrings V of κ(y) containing the image of R (`isIntegralElem_of_forall_valuationSubring`). The valuative criterion lifts Spec V → Spec R to X compatibly with Spec κ(y) → X; the closed point of Spec V goes to a specialization x of y, and the induced map 𝒪_{X,x} → V agrees with 𝒪_{X,x} → κ(y) because Spec 𝒪_{X,x} → X is a monomorphism (`eq_of_SpecMap_comp_fromSpecStalk_eq`). So the given preimage of γ in 𝒪_{X,x} puts γ in V.

If R is local, y lies over its closed point and γ ≠ 0, `isUnit_of_residue_eq` proves that every such preimage of γ in a stalk at a specialization of y is a unit. The image of R in κ(y) is a field, so the integral element γ has its inverse γ⁻¹ again in the image of that stalk; if the preimage t were not a unit, 1 − t·t′, with t′ a preimage of γ⁻¹, would be a unit mapping to 0.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Vanishing/ResidueFunctionIntegral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
