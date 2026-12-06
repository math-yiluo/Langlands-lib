# Invertible twists and relative ampleness on the Rees blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.TwistAmple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.RelativeProj.Situation.relativeProjToBase_preimage_eq_opensRange` says that the part of a relative Proj lying over an affine open of the base is the range of the chart there.

For an ideal sheaf I and an affine open W, the degree-one generation of the Rees algebra makes each chart twist invertible (`isInvertibleModule_twistingSheaf_reesSituation`). With finite generation of I on W, the chart is quasi-compact and every point lies in a degree-one standard affine open. This gives `isAmple_twistingSheaf_reesSituation` for the degree-one twist.

For a twist transition on the blowup, `isInvertibleModule_twist_reesSituation` checks invertibility on its charts, which are the preimages of the affine opens. If I is of finite type, `isRelativelyAmple_twist_reesSituation` gives relative ampleness of the degree-one twist, using quasi-compactness of the blowup morphism and the chartwise ample calculation transported to each inverse image. Invertibility does not need finite type.

The module docstring also mentions the canonical transition datum and the corresponding statements for `blowUpTwist`, which are in other modules, and the projectivity of the blowup morphism (part (1) of Tag 02NS) with its combination with relative ampleness, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/TwistAmple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
