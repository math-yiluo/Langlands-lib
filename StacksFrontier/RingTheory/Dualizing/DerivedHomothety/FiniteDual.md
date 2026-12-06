# Comparing derived coextension with the derived dual of the target

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.FiniteDual`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A →+* B` be a homomorphism of commutative rings, and let `ω ∈ D(A)` be given with an isomorphism to a bounded-below complex `I` of injective `A`-modules. `Dualizing.targetSingle f` is `B` (universe-lifted) placed in degree 0 in `D(A)`.

- `Dualizing.derivedHomObjIsoCoextend`: for K-injective `I`, `RHom_A(B, I) ≅ Hom_A(B, I)` (degreewise coextension).
- `Dualizing.restrictScalarsDerivedHomModelIso`, `Dualizing.restrictScalarsDerivedHomIso`: `RHom_A(B, ω)`, restricted to `D(A)`, is isomorphic to the internal derived Hom `RHom_A(B[0], ω)`; both are computed on `I`, and `coextendComplexIsoHomComplexSingle` matches the two complexes.
- `Dualizing.finite_homology_targetSingle`: for `f` finite, `B[0]` has finite cohomology over `A`.
- `Dualizing.dualRestrictScalarsDerivedHomIso`: for `A` Noetherian, `f` finite and `ω` dualizing, `RHom_A(RHom_A(B, ω), ω) ≅ B[0]`, by biduality at `B[0]`.
- `Dualizing.subsingleton_hom_derivedHom_shift`: under the same hypotheses, `Hom_{D(B)}(RHom_A(B, ω), RHom_A(B, ω)[n]) = 0` for `n ≠ 0`. The adjunction of Stacks Tag 0A70 turns it into `Hom_{D(A)}(RHom_A(B, ω), ω[n])`, the degree-`n` cohomology of `B[0]`.
- `Dualizing.isDualizingComplex_derivedHom_of_finite_of_endLinearEquiv`: for `A`, `B` Noetherian, `f` finite and `ω` dualizing, `RHom_A(B, ω)` is dualizing over `B` provided `End_{D(B)}(RHom_A(B, ω)) ≃ₗ[B] B` is given.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/FiniteDual.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
