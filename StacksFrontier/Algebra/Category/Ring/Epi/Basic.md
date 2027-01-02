# Basic

Module `StacksFrontier.Algebra.Category.Ring.Epi.Basic`.

An *epimorphism of rings* is a right-cancellable map of commutative rings, that is an
epimorphism in the category `CommRingCat`. Mathlib's class `Algebra.IsEpi R S` says this of
`algebraMap R S`, in the equivalent form that the multiplication map `S ⊗[R] S → S` is
injective (`CommRingCat.epi_iff_epi`).

## Selected declarations

- `CommRingCat.epi_tfae` (theorem)
- `ringHom_tensor_ext_left_right` (theorem)
- `CommRingCat.epi_ofHom_iff` (theorem)
- `inducedLocalizationMap` (definition)
- `Algebra.IsEpi.surjective_algebraMap_of_field` (theorem)
- `epi_includeLeftRingHom_of_epi` (theorem)
- `localized_tmul_sub_eq_zero` (theorem)
- `LocalizationS` (definition)
- `CommRingCat.epi_ofHom_iff_tmul` (theorem)
- `Algebra.IsEpi.tower_top` (theorem)
- `mappedPrimeCompl` (definition)
- `inducedLocalizationMap_comp_algebraMap` (theorem)
- `faithfullyFlat_epimorphism_isIso` (theorem)
- `CommRingCat.epi_ofHom_iff_forall_prime` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/Algebra/Category/Ring/Epi/Basic.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 382 · add_to_stacks 04VP "The case `C = CommRingCat` of the general categorical fact."   CategoryTheory.epi_comp
- Line 384 · add_to_sga "3 IV 1.4" CategoryTheory.epi_comp
- Line 518 · ega "0 19.8.3" — `abbrev LocalizationS {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)`
- Line 527 · ega "0 1.5.1" "special case" — `noncomputable def inducedLocalizationMap {R S : Type u} [CommRing R] [CommRing S]`
- Line 580 · ega "0 1.7.1" "partial" · sga "3 V 4.1.3" "more general" — `theorem eq_zero_of_localized_maximal {R M : Type u} [CommRing R]`
- Line 704 · add_to_stacks 04VT "a ring map is surjective iff it is a finite epimorphism"   RingHom.surjective_iff_epi_and_finite
- Line 742 · sga "3 VIB 12.1" "affine case" · sga "3 XI 3.9" "Affine case" — `theorem faithfullyFlat_epimorphism_isIso`
