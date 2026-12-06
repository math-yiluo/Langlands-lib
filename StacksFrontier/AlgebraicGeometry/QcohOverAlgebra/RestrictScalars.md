# Reflecting generators under restriction of scalars

Module `StacksFrontier.AlgebraicGeometry.QcohOverAlgebra.RestrictScalars`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of sheaves of rings R → R′ on a site with the stated weak sheafification assumptions, restriction of scalars reflects isomorphisms, colimits (of any shape over which abelian groups have colimits) and epimorphisms, and preserves finite limits. The instances use the underlying sheaves of abelian groups.

`freeComparison` maps the free R-module on an index set to the restriction of the free R′-module on that set. The map specified by a family of sections factors through this comparison. If the original family generates after restriction, the factorization and reflection of epimorphisms show that it already generates over R′ (`generatingSectionsOfRestrictScalars`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohOverAlgebra/RestrictScalars.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
