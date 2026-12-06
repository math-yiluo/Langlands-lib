# Decomposing generic-point evaluation by component

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPointMapComponents`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For schemes X and Y over S, with the irreducible components of X enumerated as `C.components` and chosen generic points (a `GenericPointMapContext`), deleting the pairwise intersections of the components gives a dense open of X whose component pieces are disjoint. This reduces evaluation of rational maps at generic points to the separate pieces.

## Component reduction

`ComponentRationalMapsOver` consists of rational maps to Y from an open inside an open of X, compatible with the structure maps to S. `IrreducibleComponentReduction` records the dense open, its cover by pairwise disjoint opens, one in each component, and the field `restrictRationalMapsEquiv`, which identifies rational maps over S from X with the product of the rational-map types on these pieces. The field `componentGenericPointMap` evaluates a map on each piece at the generic point: its point is the value of any representative over S there, and its stalk map is the representative's stalk map carried through the open immersions of its domain, the piece and the dense open into X. Evaluation after restriction agrees with `genericPointMapForRationalMaps`.

`nonempty_irreducibleComponentReduction` proves that this data exists. The complement of the intersections contains all the chosen generic points, so it is dense (`dense_of_generic_points_mem_open`: an open containing every chosen generic point is dense). A representative restricts to dense domains on each piece; conversely, representatives on the pieces glue on the union of their disjoint domains. Equivalence of representatives on dense opens gives the two inverse laws.

## Surjectivity

`surjective_genericPointMap_iff_components` says that, for a reduction R, the generic-point map is surjective exactly when the product of the local-data types `C.GenericPointLocalMap i` is empty or every `R.componentGenericPointMap i` is surjective. The empty alternative accounts for vacuous surjectivity; otherwise one fixes the other coordinates of a family and varies a single one.

## Watch for

The module docstring also announces a componentwise criterion for injectivity; the file does not hold it. The component opens are opens of the dense open, not of X.

This is the reduction to irreducible source schemes for the generic-point map in Tag 0BX8.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericPointMapComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 54 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GenericPointMapContext.assembleComponentPullbacks_equiv`, `AlgebraicGeometry.GenericPointMapContext.componentGenericPoint_mem_componentOpen`, `AlgebraicGeometry.GenericPointMapContext.genericPoint_not_mem_inter_component`, `AlgebraicGeometry.GenericPointMapContext.injective_genericPointMap_iff_components`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
