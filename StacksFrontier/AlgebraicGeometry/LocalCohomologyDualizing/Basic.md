# The canonical map from derived power torsion to local cohomology

Module `StacksFrontier.AlgebraicGeometry.LocalCohomologyDualizing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal I in a commutative ring, applying derived power torsion and the comparison into the derived category of modules with power-torsion cohomology gives a functor mapping naturally to local cohomology supported on the vanishing locus of I; `compareTorsionFunctors` is this natural transformation. By `compareTorsionFunctorsData_nonempty`, there is a transformation each of whose components is the unique factorization of the canonical derived torsion counit through the local-cohomology counit, obtained from the latter's adjunction; naturality follows from naturality of the torsion counit. `compareTorsionFunctorsData` chooses it together with this characterization. The modules on the local-cohomology side live in the enlarged universe `max u v`. The transformation is constructed; its invertibility is not asserted.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6U](https://stacks.math.columbia.edu/tag/0A6U) | `compareTorsionFunctors` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocalCohomologyDualizing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
