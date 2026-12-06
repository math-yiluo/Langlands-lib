# Local pure tensors and their differential

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.LocalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with weak `AddCommGrpCat` sheafification and `WEqualsLocallyBijective`, with the sheaf tensor additive in each variable and the total complexes existing, take the total tensor of cochain complexes K and L. A section k of Kᵗ and a section l of Lʳ over W define a section in total degree c = t + r. The definition `tensorComplexSection` applies `tensorComplexTmulMap`, the sheafification unit followed by the inclusion of the (t, r) summand, to the presheaf pure tensor. These sections are bilinear (`tensorComplexSection_add_left`, `_add_right`, `_smul_left`, `_smul_right`), commute with restriction (`tensorComplexSection_restrict`), and are by definition the sections read on the slice (`tensorComplexOverSection_eq`).

`ι_tensorComplex_d` computes the differential on the (t, r) summand inclusion as (dK ⊗ 1) into the (t + 1, r) summand plus (−1)ᵗ (1 ⊗ dL) into the (t, r + 1) summand, from the bicomplex signs ε₁ = 1, ε₂ = (−1)ᵗ. Evaluating it on a pure tensor through unit naturality gives `tensorComplexOverSection_d`, the Leibniz rule for the restricted pure tensors: d(k ⊗ l) = dk ⊗ l + (−1)ᵗ k ⊗ dl, the two terms in their summands of the next total degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/LocalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.bijective_val_app_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
