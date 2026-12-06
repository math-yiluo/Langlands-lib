# Linearity of a right derived functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C, D and H be R-linear preadditive categories over a ring R, and let L : C → D be an R-linear localization at W. If F : C → H is R-linear and α : F → RF∘L exhibits RF as a right derived functor, `Functor.linear_of_isRightDerivedFunctor` gives R-linearity of RF. For r in R, the natural endomorphisms RF(r·id) and r·id of RF agree after restriction and precomposition with α, by naturality and linearity of L and F. The right derived universal property makes them equal, which implies preservation of scalar multiples of all morphisms.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
