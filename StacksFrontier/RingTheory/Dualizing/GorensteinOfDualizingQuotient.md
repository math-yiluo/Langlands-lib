# Rank-one dualizing modules and Gorenstein quotients

Module `StacksFrontier.RingTheory.Dualizing.GorensteinOfDualizingQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that a Noetherian local domain is Gorenstein when a dualizing module of it is a quotient of a module whose torsion-free part is free of rank one, as in the last step of Stacks Tag 0BBV.

## Main results

- `isGorensteinLocalRing_of_linearEquiv`: a Noetherian local ring with a dualizing module isomorphic to the ring is Gorenstein.
- `isGorensteinLocalRing_of_surjective_of_quotient_torsion`: let `B` be a Noetherian local domain, `ω` a dualizing module and `M → ω` a surjection with `M ⧸ torsion ≅ B`. Then `B` is Gorenstein. Since `ω` is torsion free and nontrivial, the surjection factors through a surjection `B → ω`, which is an isomorphism.
- `idealTensorMul`: for an ideal `J` of `A` and an `A`-algebra `C`, the multiplication map `C ⊗_A J → C`; `range_idealTensorMul` identifies its image with `J C`, and `ker_idealTensorMul` its kernel with the torsion submodule when `A → C` is an injective map of domains and `J ≠ 0`.
- `nonempty_quotient_torsion_tensor_ideal`: in that situation, if `J C = (t)`, then `(C ⊗_A J) ⧸ torsion ≅ C`.
- `isGorensteinLocalRing_of_surjective_tensor_of_linearEquiv_ideal`: let `A → B` be an injective map from a domain to a Noetherian local domain, `J ≠ 0` an ideal of `A` with `J B` principal, and `ω` an `A`-module isomorphic to `J`. If some dualizing module of `B` is a quotient of `B ⊗_A ω`, then `B` is Gorenstein.
- `finrank_localizedModule_eq_one_of_isDualizingRingModule`: a dualizing module of a Noetherian domain has rank one over the fraction field; its localization is a dualizing complex over the field, hence a simple object, hence a line (`finrank_eq_one_of_simple_single`).
- `exists_linearEquiv_ideal_of_isDualizingRingModule`: a dualizing module of a Noetherian domain is isomorphic to a nonzero ideal; being finite, torsion free and of rank one, it embeds in the fraction field and a common denominator moves it into the ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/GorensteinOfDualizingQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
