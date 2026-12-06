# Projective modules as flat Mittag-Leffler direct sums of countably generated modules

Module `StacksFrontier.Algebra.MittagLeffler.ProjectiveCharacterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `M` an `R`-module. The file proves Tag 059Z: `M` is projective if and only if it is flat, Mittag-Leffler, and a direct sum of countably generated modules.

## Main result

- `Module.projective_iff_flat_and_mittagLeffler_and_exists_sSupIndep_countable_span (R : Type u) [Small.{v} R] (M : Type v)` (also `Stacks.MittagLeffler.ProjectiveCriterion.solution`): `Module.Projective R M` holds if and only if `Module.Flat R M` holds, every map `f : P → M` from a finitely presented `P` has a map `g : P → Q` into a finitely presented `Q` with `Ker(f ⊗ id_T) = Ker(g ⊗ id_T)` for all `T` (all in `Type v`; condition (1) of Tag 059E), and there is a set `S` of submodules of `M` with `sSupIndep S`, `sSup S = ⊤` and each member spanned by a countable subset of `M`.

Private lemmas show that a submodule is spanned by a countable subset of `M` exactly when it is countably generated as a module, that a flat Mittag-Leffler external direct sum of countably generated modules is projective, and the same for an internal decomposition.

## Proof

Forward: a projective module is flat, Mittag-Leffler by `Module.mittagLeffler_of_projective` (Tag 059R), and decomposes by Kaplansky's theorem (Tag 058Y, `Submodule.exists_sSupIndep_countable_span_projective_of_projective`). Converse: the decomposition gives a linear equivalence `⨁ N : S, N ≃ M` along which flatness and the Mittag-Leffler condition transport (`Module.mittagLeffler_of_linearEquiv`); each summand is flat (`Module.Flat.directSum_iff`), Mittag-Leffler (Tag 059P, `Module.mittagLeffler_directSum_iff`) and countably generated, hence projective by Tag 059X, and a direct sum of projective modules is projective.

## Watch for

- The direct sum decomposition is internal: an independent set of submodules with supremum `⊤`, not an isomorphism with an external direct sum.
- Countable generation of a summand is a countable spanning subset of `M`.
- The Mittag-Leffler condition is written out inline, with test modules in `Type v`; hence `Small.{v} R`, which holds when `R` and `M` share a universe.

## References

Tag 059Z; the comments also cite Tags 058W, 058X, 058Y, 0590, 059E, 059M, 059N, 059P, 059R, 059X, 059Y, 05A3, 05CQ, 05D6 and 0AS7.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059Z](https://stacks.math.columbia.edu/tag/059Z) | `Module.projective_iff_flat_and_mittagLeffler_and_exists_sSupIndep_countable_span` | Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M, 059N, 059P, 059R, 05CQ, 05D6 and 059X; the direct sum decomposition internally, as an independent set of submodules of `M` with supremum `⊤`, as in 058W and 058Y, with countable generation as a countable spanning set, as in 0590. Test data in the universe of `M`, whence `Small.{v} R`. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/ProjectiveCharacterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
