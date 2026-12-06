# Products and coproducts of right differential graded modules

Module `StacksFrontier.Algebra.DGA.Abelian.AbelianComplete`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra over a commutative ring, the category of right differential graded modules over that algebra has products and coproducts indexed by types in the universe of the module carriers (`instHasProducts`, `instHasCoproducts`). The product proof uses the coordinate projections and lift, whose uniqueness holds coordinatewise. The coproduct proof uses the inclusions and descent map; uniqueness follows because each element is a finite sum of its coordinate inclusions.

The module docstring announces abelianness and arbitrary limits and colimits; the instances here concern discrete diagrams.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/Abelian/AbelianComplete.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `differentialGradedModule_abelian`, `differentialGradedModule_hasColimits`, `differentialGradedModule_hasLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
