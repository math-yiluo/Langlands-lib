# Coherence of higher direct images on a base cover

Module `StacksFrontier.AlgebraicGeometry.CoherentImageLocalBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be a morphism of schemes, F an `𝒪_X`-module and p ∈ ℕ. Higher direct images are taken with `Functor.rightDerived`, indexed by ℕ, not with `rightDerivedPlus`.

- `isCoherent_restrict_rightDerived`: for an open V of S, if `R^p (f ∣_ V)_*` of the restriction of F to `f⁻¹(V)` is coherent, then the restriction to V of `R^p f_* F` is coherent. This is the restriction isomorphism of Tag 01E5 together with invariance of coherence under isomorphism.
- `isCoherent_rightDerived_of_cover`: if `V : I → S.Opens` has supremum ⊤ and the hypothesis above holds for every `V i`, then `R^p f_* F` is coherent, because coherence is local on S.

There is no hypothesis on f, on F (no finiteness or quasi-coherence) or on S (no Noetherian condition).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentImageLocalBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
