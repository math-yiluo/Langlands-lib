# Cardinality

Module `StacksFrontier.Gerbe06QD.Algebra.Category.Ring.Epi.Cardinality`.

This companion imports `StacksFrontier.Algebra.Category.Ring.Epi.Cardinality` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `isEpi_field_surjective` (theorem)
- `exists_matrix_factorization_of_coordRelations` (theorem)
- `equationalCriterion_bilateral` (theorem)
- `tmul_algebraMap` (theorem)
- `epi_module_finite_of_finite` (theorem)
- `tmul_one_eq_one_tmul_iff` (theorem)
- `HasMF_neg` (theorem)
- `epi_quotient_baseChange` (theorem)
- `epi_card_le` (theorem)
- `epiRelation_hasMF_neg` (theorem)
- `epi_residue_surjective` (theorem)
- `assocTriple` (definition)
- `exists_linearMap_one_eq_zero_of_forall_algebraMap_ne` (theorem)
- `fg_top_of_sup_smul_top` (theorem)

## Local dependencies

- `StacksCore.Tactic.EgaSgaAttribute`
- `StacksFrontier.Algebra.Category.Ring.Epi.Cardinality`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 501 · ega "0 7.1.13" "special case" · sga "3 III 4.6.4" "more general" · sga "3 VIB 6.2.2" "cokernel vanishing" · sga "3 VIII 6.2" "nilpotent Nakayama step" — `theorem fg_top_of_sup_smul_top {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]`
- Line 563 · ega "0 21.1.6.1" "special case" — `theorem isEpi_field_surjective (k A : Type u) [Field k] [Field A] [Algebra k A]`
- Line 580 · sga "3 VIIB 1.3" "special case" — `theorem isEpi_field_surjective' (k A : Type u) [Field k] [CommRing A] [Algebra k A]`
