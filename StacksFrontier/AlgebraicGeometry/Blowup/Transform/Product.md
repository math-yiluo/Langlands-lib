# Blowing up a product ideal as two successive blowups

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.Product`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaves I and J on X, `sequentialBlowUpOver` first blows up I and then the inverse image of J. The inverse image of I·J on the result is effective Cartier (`isCartierOver_sequentialBlowUpOver`): it is the product of the exceptional divisor of the second blowup with the pullback of that of the first, effective Cartier by Tag 0809. Conversely an object over X on which the product ideal becomes effective Cartier has both factors effective Cartier; the two blowup universal properties give its unique map to the sequential blowup. Thus `isTerminal_sequentialBlowUpOver` makes it terminal for the product centre, and `blowUpMulIso` identifies it with the blowup in I·J, over X. The uniqueness of this isomorphism, announced in the module docstring, is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [080A](https://stacks.math.columbia.edu/tag/080A) | `blowUpMulIso` | canonical isomorphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/Product.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.blowUpMulIso_unique`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
