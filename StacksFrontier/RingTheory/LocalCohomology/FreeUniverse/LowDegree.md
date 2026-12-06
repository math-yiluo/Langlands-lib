# Sections and degree zero of the affine localization triangle

Module `StacksFrontier.RingTheory.LocalCohomology.FreeUniverse.LowDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `I = (f₁, …, f_r)` in a commutative ring `R`, let `U = Spec R ∖ V(I)`. `cechSectionsIsoFree` identifies `H⁰` of the small Čech complement object with `Γ(U, M̃|U)`. It identifies `H⁰` with degree-one Čech cocycles, then glues the sections on the cover by the `D(fᵢ)`. The identification is natural in `M` (`cechSectionsIsoFree_naturality`), and `cechSectionsIsoFree_restriction` computes the second arrow on `H⁰` as `m ↦ m/1`.

`cechLocalizationTriangleDataFree` combines these facts with the distinguished triangle with terms `RΓ_{V(I)}(M[0])`, `M[0]` and the Čech complement object. The first arrow is the local cohomology counit. The module universe is independent of the ring universe. See [Stacks 0DWR](https://stacks.math.columbia.edu/tag/0DWR) and [0A6Q](https://stacks.math.columbia.edu/tag/0A6Q).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/FreeUniverse/LowDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
