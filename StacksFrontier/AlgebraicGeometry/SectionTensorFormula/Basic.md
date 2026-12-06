# Comparing the sectionwise and sheaf tensor products

Module `StacksFrontier.AlgebraicGeometry.SectionTensorFormula.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with commutative structure sheaf, weak sheafification of abelian presheaves and `WEqualsLocallyBijective`, `tensorSheafIsoTensorObj` identifies sheafification of the sectionwise tensor of F, G with the monoidal sheaf product `F ⊗ G`. It uses the inverse monoidality isomorphism of sheafification and the tensor of its counit isomorphisms at F, G.

`tensorPresheafIsoTensorObj` forgets this isomorphism to presheaves; `tensorPresheafIsoTensorObj_hom` identifies its forward map with the underlying forward map. `toTensorSection` is the comparison from the raw sectionwise tensor to the underlying presheaf of `F ⊗ G`, obtained by composing the sheafification unit with that forward map. The raw comparison is not asserted to be a sectionwise isomorphism. The module docstring also announces that the sheafification unit of the sectionwise tensor product is locally surjective and locally injective; those results are not in the file.

Stacks Project, Tag 05NA and Tag 01CA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionTensorFormula/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 4 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SectionTensorFormula.isLocallyInjective_toSheafify_tensor`, `Stacks.SectionTensorFormula.isLocallySurjective_toSheafify_tensor`, `Stacks.SectionTensorFormula.toSheafify_comp_eq_toTensorSection`, `Stacks.SectionTensorFormula.toSheafify_eq`, `Stacks.SectionTensorFormula.toTensorSection_app_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
