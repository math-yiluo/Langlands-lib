# The tensor associator on homogeneous local sections

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.AssociatorOnLocalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with weak abelian-group sheafification and the local-bijectivity condition, `moduleTensorSection` sends a sectionwise pure tensor into the sheaf tensor product. The lemmas `moduleTensorSection_whiskerRight` and `moduleTensorSection_whiskerLeft` apply a morphism to one factor. The identity `moduleAssociator_moduleTensorSection` reassociates three such sections without a sign.

For cochain complexes with the stated additive tensor bifunctor and total tensor products, let x, y, and z be local sections in degrees a, b, and d. The lemmas `tensorComplexSection_eq_ι₁₂` and `tensorComplexSection_eq_ι₂₃` express the two parenthesizations as images under the two summand maps into total degree a + b + d. By `ι₁₂_comp_associator_hom_f`, the complex associator intertwines these maps with the module associator. Hence `associator_tensorComplexSection` sends (x ⊗ y) ⊗ z to x ⊗ (y ⊗ z) in the total complexes, with no sign.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/AssociatorOnLocalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.tensorComplexSection_eq_ι`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
