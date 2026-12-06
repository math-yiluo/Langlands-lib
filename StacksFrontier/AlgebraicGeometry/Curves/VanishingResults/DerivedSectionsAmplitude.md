# An upper cohomological bound for derived global sections

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DerivedSectionsAmplitude`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isLE_derivedGlobalSectionsOver_obj_of_isZero_hgroup` assumes that cohomology of every quasi-coherent sheaf vanishes from degree `N` onward. Derived global sections then carry any complex with quasi-coherent cohomology and upper bound `b` into complexes with upper bound `b+N−1`. The vanishing premise is transferred by `isZero_rightDerived_globalSectionsOver_obj_of_isZero_hgroup`: if the group `Hⁿ(X, M)` vanishes, so does the `n`th right derived functor of `A`-linear global sections at `M`.

For a proper scheme over a field of dimension at most `d`, the dimension bound supplies vanishing starting at `d+1`. Thus `isLE_derivedGlobalSectionsOver_obj_of_topologicalKrullDim_le` gives the upper bound `a+d` for the derived global sections of a complex bounded above by `a` with quasi-coherent cohomology, and `isZero_derivedCohomology_of_isLE_of_topologicalKrullDim_le` deduces that its cohomology is zero in every degree greater than `a+d`. The specializations to `d = 1` announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DerivedSectionsAmplitude.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isLE_derivedGlobalSectionsOver_obj_of_topologicalKrullDim_le_one`, `AlgebraicGeometry.isZero_derivedCohomology_of_isLE_of_topologicalKrullDim_le_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
