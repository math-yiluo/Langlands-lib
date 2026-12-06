# Open–closed factorization and a compactification criterion

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A quasi-compact immersion factors as an open immersion followed by a closed immersion (`exists_isOpenImmersion_isClosedImmersion`). If a composite `g ≫ q` is quasi-compact and `q` is separated, `quasiCompact_of_comp_isSeparated` shows that `g` is quasi-compact by cancelling the quasi-separated morphism `q`.

For a morphism property `P`, `ImmersionIntoProjective P` asks that every quasi-projective morphism over a quasi-compact quasi-separated base admit an immersion into a scheme with structure morphism satisfying `P`. Under this hypothesis, `exists_isOpenImmersion_isProjective` factors a quasi-projective morphism over such a base as an open immersion followed by a morphism satisfying `P`. It also assumes that maps satisfying `P` are separated and that precomposition by a closed immersion preserves `P`. Quasi-compactness of the initial immersion follows by cancellation, and the open–closed factorization then gives the result. The existence of the initial immersion is a premise here. The module docstring also lists a result that the condition holds for the trivial predicate; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.QuasiProjectiveCompactification.immersionIntoProjective_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
