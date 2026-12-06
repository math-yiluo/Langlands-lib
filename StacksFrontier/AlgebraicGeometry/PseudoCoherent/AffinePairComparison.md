# Transporting relative pseudo-coherence between affine pairs

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsPseudoCoherentFromAfterSomeImmersion` asks for a closed immersion into finite-dimensional affine space over the target such that the derived pushforward of the given object is m-pseudo-coherent. For a pseudo-coherent locally finite type map p between affine bases, `isPseudoCoherentFromAfterSomeImmersion_comp` passes the condition from g to g ≫ p. The reverse implication, `isPseudoCoherentFromAfterSomeImmersion_of_comp`, also assumes the source is affine and g locally of finite type. Both directions compare affine-space embeddings using pseudo-coherence of the pushed-forward structure sheaf over the larger base (`pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_pseudoCoherent`).

For g : A ⟶ T locally of finite type between affine schemes, restriction to an affine open of A preserves the condition (`isPseudoCoherentFromAfterSomeImmersion_restrict`). For f locally of finite type, the corresponding affine-pair rules `IsPseudoCoherentFromOnAffinePair.of_le_source`, `.of_le_base` and `.of_base_le` allow shrinking the source, shrinking the affine base when the source still maps into the smaller one, and enlarging the affine base. The restriction comparison identifies a single restriction with two successive ones before testing the pushforward.

`isPseudoCoherentFromOnAffinePair_of_forall_mem` assembles pointwise basic-open tests on an affine source chart, via a finite subcover. Applying the affine-pair moves to the covers in the relative definition, `isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom` gives the implication from relative pseudo-coherence to the condition on every compatible pair (Tag 09UJ, (1) ⇒ (2)).

The module docstring also announces the equivalence of Tag 09UJ; only this implication is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affinePairComparison`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
