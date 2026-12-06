# Open restriction commutes with derived pushforward along a closed embedding

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedRestrictPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces i : Z → X whose underlying map is a closed embedding, an open U of X and V = i⁻¹U, `derivedRestrictPushforwardIso` is a natural isomorphism `Ri_* ⋙ (·)|_U ≅ (·)|_V ⋙ R(i|_V)_*` of functors D(𝒪_Z) → D(𝒪_{X|U}), where the restricted morphism i|_V : Z|_V → X|_U is again a closed embedding. `derivedRestrictPushforwardObjIso` is its component (Ri_*E)|_U ≅ R(i|_V)_*(E|_V) at an object E. Both functors are induced on derived categories by exact functors of modules, so `Functor.mapDerivedCategoryCompIsoOfCompIso`, applied to the module-level isomorphism `restrictPushforwardIso` and to the identity of the exact composite of restriction to V and pushforward along i|_V, identifies both sides with the functor that composite induces. No quasi-coherence or boundedness assumption is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedRestrictPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
