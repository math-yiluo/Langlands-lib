# Counit of module sheafification and the symmetric algebra

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a locally bijective comparison from a ring presheaf to a sheaf of rings and weak sheafification of abelian groups with locally bijective weak equivalences, `sheafifyCounitIso` identifies sheafifying the underlying restricted-scalars presheaf of a module sheaf with that sheaf. The unit and counit formulas on sections follow from the adjunction triangles; `sheafifyCounitIso_map_comp_apply` reads the adjoint of a presheaf map on a section.

`SheafOfModules.GradedAlgebra.IsUniversal.ofIso` transports a universal property of a sheaf of graded algebras along an isomorphism of the generating sheaf of modules, provided the property of generators transports; since precomposing with an isomorphism preserves the commuting-image condition (`pairwiseCommutes_comp_iff`), this gives `isSymmetricAlgebra_ofIso`.

Over a sheaf of commutative rings, on a site where forgetting commutativity preserves sheaves and with the sheafification hypotheses above in the ring universe, which is also the module universe, `sheafifiedSymmetricAlgebra` sheafifies the sectionwise symmetric pieces of a module sheaf F along the identity; `sheafifiedSymmetricGenerator` uses the counit identification `sheafifiedValIso` to map F into degree one. The result `isSymmetricAlgebra_sheafifiedSymmetricAlgebra` transports the symmetric-algebra property of the sheafified sectionwise algebra along that isomorphism. The lemma `symmetricPiece_eq_zero_of_neg_sheafifiedSymmetricAlgebra` makes negative-degree sections zero by sheafifying the zero pieces. The same site hypotheses give coproducts indexed by ℕ for module sheaves.

The module docstring also announces the tensor and exterior algebras and the identification of the pieces of the tensor algebra with tensor powers; only the symmetric algebra is constructed in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExteriorSymmetricConstruction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 15 are kept. The 51 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
