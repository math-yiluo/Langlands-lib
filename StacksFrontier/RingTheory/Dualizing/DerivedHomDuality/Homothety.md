# Canonical biduality from the dualizing hypotheses

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.Homothety`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian commutative ring, `ω` a dualizing complex and `K` an object of `D(A)` (standard model, modules in universe `max u v`).

## Main results

- `Dualizing.isIso_dualizingBidualityMor_of_finiteCohomology`: if every cohomology module of `K` is finite, the canonical morphism `K ⟶ RHom_A(RHom_A(K, ω), ω)` is an isomorphism.
- `Dualizing.isIso_dualizingBidualityMor_of_isDualizingComplex`: the same, assuming instead that every truncation `τ≤n` of the preimage of `K` under the scalar equivalence with `ULift A`-modules is pseudo-coherent.

The second applies the criterion `isIso_dualizingBidualityMor_of_truncLE_pseudoCoherent`, whose other three hypotheses are read at the scalar preimage of `ω` and are supplied here:

- `Dualizing.isIso_derivedHomothety_ulift_of_isDualizingComplex`: the derived homothety of `ω` is invertible (from `isIso_derivedHomothety_of_restrictScalars_isDualizingComplex` along `ULift A ≃+* A`).
- `Dualizing.hasInjectiveAmplitude_scalarPreimage`, `Dualizing.hasFiniteInjectiveDimension_scalarPreimage`: injective amplitude, hence finite injective dimension, transport along `Dualizing.uliftRestrict`, restriction of scalars along `ULift A ≃+* A`, an exact equivalence preserving injectives.
- `Dualizing.derivedHomSelfIsoUnit`, `Dualizing.torAmplitude_derivedHomSelf`: `RHom(ω, ω)` is isomorphic to the tensor unit, so it has Tor amplitude `[0, 0]`.

The first follows from the second through:

- `Dualizing.finite_homology_truncLEObj`, `Dualizing.isPseudoCoherent_truncLEObj`: over a Noetherian ring, the truncations `τ≤m` of an object with finite cohomology have finite cohomology (by the truncation triangle) and are pseudo-coherent.
- `Dualizing.uliftRestrictHomologyIso`, `Dualizing.finite_homology_scalarPreimage`, `Dualizing.isPseudoCoherent_truncLE_scalarPreimage`: restriction of scalars commutes with cohomology, so finiteness and pseudo-coherence of truncations pass to the scalar preimage.
- `Dualizing.restrictScalarsSemilinearEquiv`, `Dualizing.finite_restrictScalars_ringEquiv`: finiteness is preserved by restriction of scalars along a ring isomorphism.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 4.9.2 | `isIso_dualizingBidualityMor_of_isDualizingComplex` | special case |
| SGA | 5 I App.7.3 | `isIso_dualizingBidualityMor_of_finiteCohomology` | special case |
| SGA | 6 III 4.9.2 | `isIso_dualizingBidualityMor_of_finiteCohomology` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/Homothety.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
