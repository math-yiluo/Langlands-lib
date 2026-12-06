# The zero twist is the structure module

Module `StacksFrontier.AlgebraicGeometry.ProjEulerSequence.ZeroTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring S and any open U of its Proj, `zeroTwistHom` sends a structure section to the section of 𝒪(0) obtained by applying the homogeneous-localization value map pointwise. This is linear over 𝒪(U). In the reverse direction a local fraction in the zero twist has numerator and denominator of the same natural degree, so is a homogeneous fraction of degree zero. This gives locally representable structure sections; injectivity of the value map proves their uniqueness and `bijective_zeroTwistHom`.

The equivalences `zeroTwistEquiv` commute with restriction, yielding `twistingSheafZeroIsoUnit`, an isomorphism `𝒪(0) ≅ 𝒪` of sheaves of modules. Its inverse is the pointwise value map (`twistingSheafZeroIsoUnit_inv_apply`). No positive-degree denominator or assumption of generation in degree one is needed.

The module docstring also announces a computation rule for the direction `𝒪(0) ⟶ 𝒪` and the identification of the inverse with the unit of the graded twisting algebra; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjEulerSequence/ZeroTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 14 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjEulerSequence.isIso_twistUnitMap`, `Stacks.AlgebraicGeometry.ProjEulerSequence.twistUnitMap_eq_twistingSheafZeroIsoUnit_inv`, `Stacks.AlgebraicGeometry.ProjEulerSequence.val_comp_twistingSheafZeroIsoUnit_hom_apply`, `Stacks.AlgebraicGeometry.ProjEulerSequence.val_twistingSheafZeroIsoUnit_hom_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
