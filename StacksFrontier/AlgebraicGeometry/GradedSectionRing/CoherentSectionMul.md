# Coherent multiplication of sheaf sections

Module `StacksFrontier.AlgebraicGeometry.GradedSectionRing.CoherentSectionMul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with additive weak sheafification and locally bijective weak equivalences, `tensorObjIso_hom_val_app_sectionTensor` identifies the monoidal tensor of two maps from the tensor unit, evaluated at the section 1, with the sheafified pure tensor of their values. Naturality of the comparison isomorphism reduces this to computing the inverse left unitor on 1, where it gives `1 ⊗ 1`.

For an invertible module L and nonnegative degrees `a, b`, `sectionMul_val_app_one` identifies multiplication in the tensor-power system with the bilinear multiplication `Stacks.SheafOfModules.TensorPower.mulBilinear` of Tag 01CU, applied to local sections; it rests on `tensorPowerMulIso_hom`, the agreement of the two multiplication isomorphisms rearranged. Transport along `natTensorPowCompare` gives `mulBilinear_natTensorPowCompare`: the product `Stacks.GradedSections.mul` of sections of iterated tensor powers maps to the product of their images in the coherent system. The identities are evaluated at every object of the site, not only at a terminal one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSectionRing/CoherentSectionMul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
