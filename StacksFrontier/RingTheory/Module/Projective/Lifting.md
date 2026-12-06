# Lifting projective modules across nilpotent ideals

Module `StacksFrontier.RingTheory.Module.Projective.Lifting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring R (not necessarily commutative), a nilpotent two-sided ideal I and a projective R ⧸ I-module Q, `Module.exists_projective_quotient_smul_top_linearEquiv_of_isNilpotent` supplies a projective R-module P, in the maximum of the universes of R and Q, with an R ⧸ I-linear isomorphism P ⧸ I•⊤ ≃ Q.

Take the free module on Q; its reduction modulo I surjects onto Q, and projectivity of Q splits this surjection, giving an idempotent on the reduction. Reduction of endomorphisms of the free module F is surjective, and its kernel is nil: an endomorphism with range in I•F has n-th power with range in Iⁿ•F = 0. Lift the idempotent and take its range, a direct summand of F and hence projective; the splitting identifies that range modulo I with Q. No finite-generation hypothesis is needed.

The module docstring also announces a finitely generated lift for a locally nilpotent ideal of a commutative ring (Stacks 0D47) and the recovery of projectivity from two reductions by ideals with zero intersection (Stacks 0H7M); neither result is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07LV](https://stacks.math.columbia.edu/tag/07LV) | `Module.exists_projective_quotient_smul_top_linearEquiv_of_isNilpotent` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 5 XV 3.Lemma3 | `Module.exists_projective_quotient_smul_top_linearEquiv_of_isNilpotent` | (ii), existence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Projective/Lifting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 18 are kept. The 10 left out are not needed by the results for which the extract is made: `exists_lift_id_mod_I_and_J`, `exists_section_mod`, `exists_section_mod_agree`, `free_glue_of_inf_eq_bot`, `inf_smul_top_eq_bot`, `isNilpotent_of_range_le_of_isLocallyNilpotent`, `lift_finite_projective_of_locallyNilpotent`, `mk_smul`, `projective_of_projective_quotient_inter_zero`, `reduceModIdeal_surjective`.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
