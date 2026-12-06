# Equality of ideals from equality on a local fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.IdealEquality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an A-algebra B of finite presentation, a prime q of B, and finitely generated ideals J ⊆ I of B, set p = q ∩ A. If B_q/IB_q is flat over A and IB_q ⊆ JB_q + pB_q, then `map_eq_map_atPrime_of_le_sup_map_comap` gives IB_q = JB_q. The surjection B_q/JB_q → B_q/IB_q is injective on the closed fibre of A_p → B_q; the non-Noetherian local flatness criterion (Tag 046Y) gives injectivity before taking the fibre. Flatness is required of the target quotient only.

`exists_notMem_map_eq_map_away_of_map_atPrime_eq` needs only J ⊆ I, finite generation of I, and equality at q, over any commutative ring B. For each generator of I choose an element outside q carrying it into J; their product g ∉ q gives IB_g = JB_g. `exists_notMem_map_eq_map_away` combines the two steps (part (2) of Tag 062Y).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/IdealEquality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
