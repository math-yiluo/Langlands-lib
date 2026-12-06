# Extending families of quasi-coherent sections by tensor powers

Module `StacksFrontier.AlgebraicGeometry.ModuleSectionExtension.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L and quasi-coherent F, suppose a finite affine cover is given by nonvanishing opens of sections in one tensor degree N. For any section a of that degree and a finite family of sections of F on its nonvanishing open, `exists_sectionPow_tensorSection_family_of_affine_cover` finds a common positive power of a such that multiplying each family member by it gives the restriction of a global twisted section. The variant `exists_tensorSection_family_of_affine_cover` packages the multiplying section existentially.

On each chart, the ratio with its trivializing section defines a basic open. Localization clears denominators, and a further common power kills the discrepancies on overlaps so the twisted sections glue. When L is ample it supplies the finite cover in a common degree. The two family results for ample L, `exists_tensorSection_family_of_isAmple` and `exists_tensorPow_tensorSection_family_of_isAmple`, use natural tensor powers and the `tensorPowModule` spelling respectively; for a section of degree `n` with `1 ≤ n`, the common twist degree is `n * e` with `e ≥ 1`. The second is deduced from the first by transporting along the equality of the two modules (`tensorSection_eqToHom`).

This is an extension statement of the kind used in Tag 01PW; it does not define or identify the graded localization comparison. The single-section forms that the module docstring lists are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleSectionExtension/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 6 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ModuleSectionExtension.exists_tensorPow_tensorSection_of_isAmple`, `Stacks.ModuleSectionExtension.exists_tensorSection_of_affine_cover`, `Stacks.ModuleSectionExtension.exists_tensorSection_of_isAmple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
