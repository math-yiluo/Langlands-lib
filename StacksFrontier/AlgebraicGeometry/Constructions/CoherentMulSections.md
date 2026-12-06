# Multiplication under comparison of tensor-power conventions

Module `StacksFrontier.AlgebraicGeometry.Constructions.CoherentMulSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with weak additive sheafification whose weak equivalences are the locally bijective maps, `natTensorPowUnitShift` compares the natural tensor powers formed with two choices of tensor unit. The comparison starts with the unit isomorphism and tensors it on the right at every successor; `unitShiftSection_mul` follows by the same recursion on multiplication maps.

For an invertible module, `tensorPowerCompare` further compares natural tensor powers with the integer-indexed tensor powers at nonnegative degrees. Under that isomorphism the multiplication of sections agrees with the bilinear multiplication of the integer-indexed powers (`mulBilinear_tensorPowerCompare`, evaluated at 1 over each object of the site). For an invertible module on a scheme, `powCompare` is this comparison, `mulBilinear_mulSections` expresses the same identity on global sections, and `powCompare_inv_app_hom_app` says that the inverse of `powCompare` undoes it on global sections. The compared degrees in this file are nonnegative. The converse identity and the degree-zero unit statements that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/CoherentMulSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 16 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentMulSections.mulSections_mulBilinear`, `Stacks.AlgebraicGeometry.CoherentMulSections.powCompare_app_inv_hom_id`, `Stacks.AlgebraicGeometry.CoherentMulSections.powCompare_hom_app_inv_app`, `Stacks.AlgebraicGeometry.CoherentMulSections.powCompare_zero_globalSection_id`, `Stacks.SheafOfModules.Invertible.natTensorPowCompare_zero_hom`, `Stacks.SheafOfModules.Invertible.tensorPowerCompareSection_id`, `Stacks.SheafOfModules.Invertible.tensorPowerCompareSection_id_app`, `Stacks.SheafOfModules.Invertible.unitShiftSection_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
