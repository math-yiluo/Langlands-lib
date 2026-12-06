# Comparison of abstract and concrete closed fibres

Module `StacksFrontier.AlgebraicGeometry.SyntomicLocus.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `R`-algebra `A` and primes `p ⊂ R`, `q ⊂ A`, take abstract prime localizations `Rₚ`, `A_q`, with the `R`-algebra structures on `A_q` compatible through `A` and through `Rₚ`. `residueFieldAlgEquiv` identifies the residue field of `Rₚ` with `κ(p)`. `closedFibreRingEquiv` compares `κ(Rₚ) ⊗[Rₚ] A_q` with `κ(p) ⊗[R] Localization.AtPrime q` by changing the tensor base and replacing the factors by their concrete models. `closedFibreRingEquiv_algebraMap` checks compatibility with residue-field scalars.

`IsCompleteIntersection.of_ringEquiv` transports a regular-local presentation across compatible ring and field isomorphisms, with both fields in the same universe. `isCompleteIntersection_closedFibre_iff` uses the comparison in both directions; it does not assume that `q` lies over `p`. `Algebra.Syntomic.of_algEquiv` transports syntomicity along an `R`-algebra isomorphism by preserving flatness, finite presentation, and the fibre condition. The module docstring also announces a criterion for syntomicity on a neighbourhood of `q` (Tag 01UE), which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SyntomicLocus/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SyntomicLocus.exists_notMem_syntomic_iff_isCompleteIntersection_fiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
