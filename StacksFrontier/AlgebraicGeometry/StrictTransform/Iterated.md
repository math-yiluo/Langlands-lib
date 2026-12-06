# Exceptional loci in iterated base change

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.Iterated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Lemmas on the exceptional loci of strict transforms under an iterated base change; the context is Stacks Tag 080I.

- `AlgebraicGeometry.Scheme.Modules.supportedSectionsSubmodule_union_eq`: if `Z ⊆ X` is closed and the `𝒪_X`-module `F` has no nonzero section supported in `W` over any open disjoint from `Z`, then the sections supported in `Z ∪ W` are those supported in `Z`. The proof restricts a section to `U ∩ (X ∖ Z)`, where it is supported in `W`, hence zero, so its germs off `Z` vanish.
- `injOn_of_isIso_morphismRestrict` and `injOn_preimage_of_isIso_morphismRestrict`: if `b : S' ⟶ S` restricts to an isomorphism over an open `V`, then `b` is injective on `b⁻¹(V)`.
- `preimage_supportSet_union_of_injOn`: if `Supp K = Supp I ∪ b(Supp J)` and `b` is injective on `b⁻¹(S ∖ Supp I)`, then `b⁻¹(Supp K) = b⁻¹(Supp I) ∪ Supp J`.
- `supportSet_exceptionalIdeal`: the support of the exceptional ideal of the blowup in `I` is the inverse image of `Supp I`. `preimage_supportSet_blowUp` combines the two for a blowup.
- `isOpenImmersion_preimage_ι_comp_fst`: for `f : X ⟶ S` and `b` an isomorphism over `V`, the projection `X ×_S S' → X`, restricted to the inverse image of `b⁻¹(V)`, is an open immersion. `exceptionalComplement_blowUp` identifies the complement of the exceptional preimage of a blowup with such an open, and `isOpenImmersion_exceptionalComplement_ι_comp_fst` is the resulting statement for blowups.
- `iso_preimage_exceptionalPreimage`: for `b : S₁ ⟶ S`, `c : S₂ ⟶ S₁` and `d : T ⟶ S` identified with `c ≫ b` over `S` by `e`, and ideal sheaves `E`, `E'`, `E''` on `S₁`, `S₂`, `T` with `e⁻¹(Supp E'') = c⁻¹(Supp E) ∪ Supp E'`, the isomorphism `Stacks.IteratedBaseChange.iso` carries the exceptional preimage for `E''` to the union of the inverse image of the one for `E` and the one for `E'`. The proof rewrites with `Stacks.IteratedBaseChange.iso_hom_snd` and `pullback.condition`.
- `iso_preimage_exceptionalPreimage_blowUp`: the case of the blowups in `I`, then in `J`, and in `K` with `Supp K = Supp I ∪ b(Supp J)`, the exceptional ideals as `E`, `E'`, `E''`.

`preimage_supportSet_blowUp`, `isOpenImmersion_exceptionalComplement_ι_comp_fst` and `iso_preimage_exceptionalPreimage_blowUp` take as an instance hypothesis that the blowup in `I` is an isomorphism over the complement of `Supp I` (Stacks Tag 02OS); the file does not supply it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/Iterated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
