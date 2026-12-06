# Pulling back homogeneous pieces of a Rees algebra

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebraComap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ Y` and an ideal sheaf `I` on `Y`, the pullback of a section lying in the `n`-th ideal power on every affine open lies in the `n`-th power of the inverse image ideal (`comap_ambient_quotient_eq_zero`). The proof tests on affine opens upstairs lying over affine opens downstairs, using that extension of ideals commutes with taking powers. Thus the image of such a section dies in the quotient by that power.

The kernel universal property gives a map `idealPowerKernelComap` from `Iⁿ` to the pushforward of the `n`-th power of the inverse image ideal, since direct image preserves kernels. Its value in the structure sheaf is the ordinary pullback of functions (`idealPowerKernelAmbient_comap`). Using this ambient description shows that the degreewise maps `reesPieceComap`, taken to be zero in negative degrees, respect multiplication and the unit (`reesPieceComap_mul`, `reesPieceComap_one`). No base-change isomorphism is asserted.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraComap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
