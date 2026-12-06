# Linearity of homology and higher right derived functors

Module `StacksFrontier.Homology.DerivedLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For abelian `R`-linear categories over a commutative ring `R`, `homologyFunctor_linear` gives `R`-linearity of cohomology of natural-number-indexed cochain complexes. With enough injectives in the source and `G` additive and `R`-linear, `rightDerived_linear` proves `R`-linearity of `RⁿG` for each `n`. Multiplying a map of injective resolutions by `r` lifts multiplication of the original morphism by `r`; comparison maps for resolutions are unique up to homotopy. Thus the chosen-resolution functor is linear in the homotopy category. Composing it with the mapped-complex functor and linear homology gives the result.

The module docstring also announces that the injective-resolution functor and the right derived functors of an additive functor are additive; these statements are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DerivedLinear.injectiveResolutions_additive`, `Stacks.DerivedLinear.rightDerived_additive`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
