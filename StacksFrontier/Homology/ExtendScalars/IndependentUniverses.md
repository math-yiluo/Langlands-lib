# Finite limits and colimits under extension of scalars

Module `StacksFrontier.Homology.ExtendScalars.IndependentUniverses`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `f : R →+* S` of commutative rings in independent universes, and `ModuleCat.extendScalars f : ModuleCat.{w} R ⥤ ModuleCat.{max v w} S`, `extendScalars_preservesFiniteLimits_of_flat` establishes preservation of finite limits when `f` is flat. The kernel comparison (`extendScalars_preservesKernel_of_flat`) identifies `S ⊗[R] ker g` with `ker (S ⊗[R] g)` by flat exactness, and preservation of kernels together with preservation of zero morphisms (`extendScalars_preservesZeroMorphisms`) yields finite-limit preservation. Without flatness, right exactness of the tensor product gives `extendScalars_preservesCokernel` and `extendScalars_preservesFiniteColimits`. Those arguments use the kernel and cokernel comparisons of the underlying linear maps.

The module docstring also announces a comparison of cohomology under flat extension of scalars, two identifications of base-changed modules and the reflection of vanishing by a faithfully flat extension; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/ExtendScalars/IndependentUniverses.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `ModuleCat.extendScalarsHomologyIso`, `ModuleCat.extendScalarsRestrictScalarsIso`, `ModuleCat.extendScalarsULiftIso`, `ModuleCat.isZero_of_isZero_extendScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
