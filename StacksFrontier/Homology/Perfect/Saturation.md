# Perfect complexes are closed under retracts

Module `StacksFrontier.Homology.Perfect.Saturation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a ring R, not necessarily commutative, `isPseudoCoherent_of_isPerfect` views a bounded finite projective representative as a bounded-above one. Conversely, `isPerfect_of_pseudoCoherent_of_ext_endpoint_vanishing` takes pseudo-coherent K with Hⁱ(K) = 0 for i < a and assumes `Ext^{-a+1}(K, N[0]) = 0` for every module N, and concludes that K is perfect. For a bounded-above finite projective model the Ext test makes the quotient by incoming boundaries in degree a projective. That quotient is finitely generated, so good truncation at the lower bound gives a bounded finite projective model.

`isPerfect_of_retract` applies this if X → Y → X is the identity and Y is perfect. Cohomological lower bounds and Ext vanishing descend to the retract, and the split triangle presents X as a biproduct summand for pseudo-coherence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Saturation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
