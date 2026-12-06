# Derived biduality and homothety criteria

Module `StacksFrontier.RingTheory.Dualizing.Biduality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `Dualizing.isIso_bidualityMor`: for a derived tensor–Hom adjunction `d` with a tensor unit `1` whose left unitor is natural and satisfies the unitor–associator triangle at all objects, the biduality map `K → RHom(RHom(K, ω), ω)` is an isomorphism when the derived homothety `1 → RHom(ω, ω)` and the internalized evaluation `internalCurryMor K ω ω` are. The biduality map is rewritten as the inverse unitor, the homothety tensored with `K`, and internalized evaluation.
- `isIso_of_naturality_of_iso` (and its instance `isIso_internalCurryMor_of_iso`): invertibility of an evaluation family with the three naturality laws moves along isomorphisms in each variable. With it, `isIso_internalCurryMor_of_isIso_evaluation` turns invertibility of the evaluation chosen by `Classical.choose` into invertibility of `internalCurryMor`, the two agreeing on K-flat and K-injective representatives, and `isIso_internalCurryMor_of_truncLE_pseudoCoherent` restates the evaluation criterion for `internalCurryMor`: `L` and `M` of finite injective dimension, `RHom(L, M)` of bounded Tor amplitude, every `τ_{≤n} K` pseudo-coherent.
- `isIso_derivedHomothety_of_isIso_homEquiv_symm` detects the homothety at any pair of representatives of `ω`; `isIso_derivedHomothety_of_quasiIso` does so for a K-flat `L`, a K-injective `I` and a chain map `f : L → I` inducing their comparison, when the chain map from the unit complex to `Hom•(L, I)` attached to `f` is a quasi-isomorphism.
- `transportHomEquiv_symm_map`, `evaluation_transport` and `bidualityMor_transport` describe transposition, evaluation and the biduality map of an adjunction transported along an additive equivalence; `isIso_bidualityMor_transport` transfers invertibility.
- Over a commutative ring `A` with modules in universe `max u v`, `dualizingBidualityMor_eq_transport` writes the biduality map as such a transport from the model over `ULift A`. `isIso_dualizingBidualityMor_of_ulift` proves biduality from invertibility of the homothety and of internalized evaluation at the scalar preimages, and `isIso_dualizingBidualityMor_of_truncLE_pseudoCoherent` replaces the evaluation hypothesis by finite injective dimension of the preimage of `ω`, bounded Tor amplitude of its internal endomorphism object, and pseudo-coherence of every truncation `τ_{≤n}` of the preimage of `K`.

## Watch for

The homothety stays an explicit hypothesis throughout; its identification with the scalar homothety of a dualizing complex is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Biduality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 24 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.derivedHomothety_eq_homZeroEquiv_symm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
