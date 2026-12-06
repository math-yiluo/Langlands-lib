# Trivializing a twisting stalk with a degree-one element

Module `StacksFrontier.AlgebraicGeometry.ProjKoszulComplex.TwistStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

At a point of Proj avoiding a homogeneous element f of degree one, `twistingSheafStalkEquiv` identifies the stalk of the twist of any integer degree d with the local ring. In the localized graded ring the generator is fᵈ, so the trivialization takes a homogeneous fraction representing the stalk to that fraction divided by fᵈ. Negative powers are allowed because f is a unit in the localization.

`twistMulLeftIntOf` defines multiplication by a homogeneous element a of degree k from twist d to any twist e with k+d = e, and `twistMulLeftIntOf_comp` shows that two such multiplications compose to multiplication by the product. The theorem `twistingSheafStalkEquiv_stalkMap_twistMulLeftInt` says that in these trivializations the stalk map of multiplication by a, in the form `twistMulLeftInt` from twist d to twist k+d, is multiplication by the degree-zero ratio a/fᵏ (`twistRatio`).

The module docstring also lists composition results for `twistMulLeftInt`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/TwistStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 23 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftIntOf_self`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt_comp`, `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistMulLeftInt_comp_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
