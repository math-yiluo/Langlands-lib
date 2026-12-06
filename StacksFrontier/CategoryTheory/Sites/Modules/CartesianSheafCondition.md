# The sheaf condition from faithfully flat module descent

Module `StacksFrontier.CategoryTheory.Sites.Modules.CartesianSheafCondition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A presheaf of modules satisfies gluing for a finite family when the associated rings of sections form a faithfully flat family and the module sections on members and overlaps are obtained by base change.

`Stacks.Sites.isSheafFor_of_finite_tensor_descent` is the underlying criterion for a presheaf of sets. It takes bijections from a base module and its relevant tensor products to the sections over the base, the family members, and the double overlaps. It assumes these bijections commute with the restriction maps, that the product of the member algebras is faithfully flat, and that each overlap algebra is the tensor product of the two member algebras with the prescribed maps.

`isSheafFor_of_isIso_restrictionBaseChange` applies this to a module presheaf over a presheaf of commutative rings. It requires the map from the base ring of sections to the finite product of the member rings to be faithfully flat and the overlap squares of rings to be pushouts. The hypotheses `hMf` and `hMpf` require cartesianness along the members and the composites from the overlaps to the base. The theorem `isSheafFor_of_cartesian` supplies those hypotheses from global cartesianness. In the two module-presheaf criteria, the module sections lie in `Type (max m r)`, where `r` is the universe of the rings of sections.

The proof transports compatibility of sections to equality in the overlap tensor products and uses faithfully flat descent of elements for the unique amalgamation. The overlaps are supplied as objects with commutative triangles to the base, so the theorem works in a category without pullbacks. The conclusion is the sheaf axiom for the specified family.

References are Tag 023M, Tag 03DX, and Tag 0H04.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/CartesianSheafCondition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
