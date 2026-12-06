# Restricting the tensor product to a slice

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site where `WEqualsLocallyBijective` holds for abelian groups, a locally bijective morphism f : P ⟶ M from a presheaf of modules to a sheaf of modules gives a bijection `homEquivOfUnit` between morphisms of sheaves out of M and morphisms of presheaves out of P, with `liftOfUnit`, `comp_liftOfUnit` and `hom_ext_of_unit`. Two sheaves receiving locally bijective morphisms from isomorphic presheaves are isomorphic by `isoOfUnits`, compatibly with induced morphisms (`isoOfUnits_naturality`).

Let X be a ringed site and U an object, with weak sheafification and `WEqualsLocallyBijective` for abelian groups on the site and on the slice over U. The isomorphism `sheafTensorOverIso` identifies the restriction of a sheaf tensor with the tensor of the restricted module sheaves. The underlying pointwise tensor of presheaves commutes with restriction, and the two sheaf tensors are obtained by sheafification. The proof uses the universal property for locally bijective maps from the presheaves to the sheaves and their compatibility with restriction to the slice. The comparison is natural in each module separately (`sheafTensorOverIso_naturality_left`, `sheafTensorOverIso_naturality_right`).

Applying the comparison to the two complexes degreewise gives the isomorphism of bicomplexes `overSheafTensorBicomplexIso`, assuming the sheaf tensors on the site and on the slice are additive in each variable and the total complexes exist. Preservation of the coproducts defining totals then gives `tensorComplexOverIso`, identifying the restricted total tensor with the total tensor formed on the slice.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.isoOfUnits_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
