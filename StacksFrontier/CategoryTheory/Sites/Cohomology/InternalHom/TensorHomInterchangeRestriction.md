# Tensor–Hom interchange commutes with restriction to a slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchangeRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object U of a ringed site and complexes `A`, `I`, `N`, `tensorHomInterchange_restrict_square` states that restricting the interchange map `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` to the slice over U agrees with forming the interchange map from the three restricted complexes. On the source side the square uses the isomorphism `tensorTotalOverIso` followed by the total tensor map of the internal-Hom restriction comparison `(derivedHomRestriction X U).complexMap`; on the target side it uses that comparison followed by `homMap` of `tensorTotalOverIso`. The file assumes weak sheafification and locally bijective weak equivalences on the site and on its slice, additivity of both tensor products, and existence of the tensor-product total complexes.

The proof evaluates the two composites on homogeneous local pure tensors and then on the local sections used to evaluate internal Hom (`tensorTotalHomSection_ext`). On each side the result is the pure tensor of the restricted first factor with the value of the restricted Hom section, so the maps of complexes are equal.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
