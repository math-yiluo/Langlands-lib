# Stalk maps for a dominant preimmersion of integral schemes

Module `StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant morphism i : Z → X of integral schemes, a point z of Z and a germ a at i(z), `dominantFunctionFieldMap_algebraMap` says that mapping a to the function field of X and then along the function-field map of i agrees with first applying the stalk map of i at z and then passing to the function field of Z. The proof transports the function-field map along the equality of i(generic point of Z) with the generic point of X and uses the compatibility of stalk maps with specialization. If i is moreover a preimmersion, the instance `isIso_stalkMap_of_isDominant_of_isPreimmersion` makes every stalk map of i an isomorphism: it is surjective because i is a preimmersion, and injective because the stalks embed in their function fields and the function-field map, a field homomorphism, is injective.

The module docstring also announces the induced isomorphism of function fields, the preservation of codimension and the invariance of orders of vanishing along a dominant preimmersion; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/OrdPreimmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Chow.coheight_eq_of_isDominant_of_isPreimmersion`, `Stacks.Chow.functionFieldEquivOfIsDominantOfIsPreimmersion`, `Stacks.Chow.functionFieldEquivOfIsDominantOfIsPreimmersion_apply`, `Stacks.Chow.ord_dominantFunctionFieldMap_of_isPreimmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
