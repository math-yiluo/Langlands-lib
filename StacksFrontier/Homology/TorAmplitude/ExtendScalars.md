# Flat representatives under flat scalar extension

Module `StacksFrontier.Homology.TorAmplitude.ExtendScalars`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat homomorphism `f : A →+* B` of commutative rings in one universe, `preservesFiniteLimits_extendScalars` and `additive_extendScalars` show that extension of scalars along `f` preserves finite limits and is additive, so it induces a functor on derived categories. `hasFlatRepresentative_extendScalars`: if an object of `D(A)` is represented by a complex of flat modules concentrated in `[a, b]`, its image in `D(B)` has such a representative in the same interval. The proof extends scalars termwise, which keeps the terms flat and the bounds, and identifies the result in `D(B)` by `mapDerivedCategoryFactors`.

The module docstring also announces the preservation of an upper bound on the Tor dimension of a module (Tag 066M), which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/ExtendScalars.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.TorAmplitude.hasTorDimensionLE_extendScalars_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
