# Modifications over the punctured spectrum of a normal surface

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.InseparablePuncturedModification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian normal local domain of dimension two and `f : X ⟶ Spec A` a modification. `AlgebraicGeometry.SeparableGoUp.puncturedPreimage` is the inverse image `U` of the punctured spectrum. `isIso_morphismRestrict_puncturedSpectrum` gives an isomorphism over that spectrum; thus `U` is nonempty (`nonempty_puncturedPreimage`) and its composite into `Spec A` is an open immersion with image the punctured spectrum. `surjective_restrict_puncturedPreimage` extends every function on `U` to `X` by the depth-two Hartogs theorem for `A`. On `U`, `isIso_stalkMap_of_mem_puncturedPreimage` and `exists_mul_eq_of_mem_puncturedPreimage` give the stalk isomorphism and write every stalk element as `a / s` with `a, s ∈ A` and `s` a unit there.

Separately, for an integral `X` over a commutative ring `A` and any open `U` with this fraction property, `exists_algebraMap_eq_thetaK` says that an additive map `θ_K` of the function field satisfying `θ_K(z / s) = θ(z sᵖ⁻¹) / s` on base fractions (`s ≠ 0`) maps the image of every stalk at a point of `U` into itself: the preimage is `θ(a sᵖ⁻¹) · s⁻¹`, using that `s` is a unit in the stalk.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/InseparablePuncturedModification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
