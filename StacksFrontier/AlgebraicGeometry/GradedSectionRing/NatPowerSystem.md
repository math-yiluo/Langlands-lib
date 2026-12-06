# Power systems of iterated tensor products and multiplication of sections

Module `StacksFrontier.AlgebraicGeometry.GradedSectionRing.NatPowerSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category, `natPowerSystem` packages the iterated nonnegative powers of L with identity comparisons at zero and successor. `natPowerSystem_mulIso` identifies its multiplication isomorphisms with `powAddIso` by recursion on the right degree. `mulMap_eq_powAdd` expresses multiplication by a section as whiskering that section into the first factor and applying the multiplication morphism, using unitor and associator coherence. Thus `mul_eq_sectionMul` identifies the product of sections with the power-system product. Here a section is a morphism from the tensor unit.

`compare_sectionMul` proves multiplicativity on these sections for the comparison of any two power systems along an isomorphism of generators, by compatibility of their multiplication maps. For an invertible sheaf L on a ringed site with the stated weak sheafification and local-bijectivity hypotheses, `natTensorPowCompare` compares the iterated powers with integer tensor powers in nonnegative degree along the identity on L. `mul_comp_natTensorPowCompare` specializes the section multiplicativity to that comparison. Compatibility with the unit sections, multiplicativity of the comparison against the multiplication isomorphisms themselves, and the version for sections in Mathlib's `SheafOfModules.sections`, all announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedSectionRing/NatPowerSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 13 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.GradedSections.natPowerSystem_sectionOne`, `Stacks.Monoidal.PowerSystem.compare_sectionOne`, `Stacks.SheafOfModules.Invertible.natTensorPowCompare_mul`, `Stacks.SheafOfModules.Invertible.natTensorPowCompare_sectionOne`, `Stacks.SheafOfModules.Invertible.sectionMul_natTensorPowCompare`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
