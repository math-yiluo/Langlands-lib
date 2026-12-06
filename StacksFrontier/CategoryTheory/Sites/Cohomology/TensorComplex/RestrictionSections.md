# Restriction comparisons on homogeneous pure tensors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.RestrictionSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

By `tensorComplexOverIso_inv_tensorComplexSection`, the inverse of `tensorComplexOverIso` takes a homogeneous pure tensor formed on the slice to the same pure tensor formed on the original site and then restricted, with no sign. The proof evaluates the map on its totalization summand (`ι_tensorComplexOverIso_inv`) and uses the degreewise tensor restriction comparison. For the construction that totalizes the presheaves first, `tensorTotalOverIso_inv_tensorTotalSectionAt` gives the same inverse formula, by transporting through the comparison of the two constructions. The corresponding forward formula `tensorTotalOverIso_hom_tensorTotalSectionAt` follows by inversion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/RestrictionSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.sliceSheafTensorAdditive`, `AlgebraicGeometry.RingedSite.sliceSheafTensorObjAdditive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
