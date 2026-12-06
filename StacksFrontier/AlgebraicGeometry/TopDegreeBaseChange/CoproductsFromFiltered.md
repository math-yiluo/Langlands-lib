# Preserving coproducts from finite subcoproducts

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.CoproductsFromFiltered`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of objects indexed by a type, its coproduct is the colimit of the finite subcoproducts over the poset of finite subsets. If a functor preserves finite coproducts and the colimits of this filtered shape, then it preserves the coproduct of the family (`isColimitMapCofan`, `preservesColimit_discreteFunctor`); with all such coproducts and colimits existing in the source, `preservesColimitsOfShape_discrete` gives preservation of all colimits of shape `Discrete α`. The proof builds the map from the image of the total coproduct to an arbitrary target cocone. Its maps on finite stages are determined by the finite coproduct property and compatible under enlarging the finite subset. They therefore descend through the preserved filtered colimit; singleton stages show that the result has the required equations on the original summands. The same equations prove uniqueness. The module docstring also announces a form of Eilenberg–Watts with directed colimits in place of direct sums, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CoproductsFromFiltered.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.EilenbergWatts.isoOfFilteredColimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
