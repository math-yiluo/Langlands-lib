# Projectivity of flat modules modulo a nilpotent ideal

Module `StacksFrontier.RingTheory.Module.Projective.NilpotentIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring, I a nilpotent ideal and M a flat R-module. `Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top` proves M projective over R when M ⧸ I•⊤ is projective over R ⧸ I; it restates `Stacks.Projective.NilpotentDescent.solution`. No finiteness of M is assumed. The proof lifts the projective reduction to a projective R-module P with P ⧸ I•P ≃ M ⧸ I•M, then lifts P → M ⧸ I•M through the surjection from M to a map f : P → M.

`LinearMap.ker_le_of_comp_mkQ_eq_of_injective`, over any ring, puts the kernel of a map inside N' when its induced map P ⧸ N' → M ⧸ N is injective. `LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top` makes a map f : P → M into a flat module bijective when P → M ⧸ I•M is surjective and ker f ≤ I•P: nilpotent Nakayama gives surjectivity, and flatness gives ker f ⊓ I•P = I•ker f, so ker f = I•ker f, which nilpotence of I forces to vanish.

The later module docstrings announce the equivalence of flatness, freeness and projectivity over a local ring with nilpotent maximal ideal (Stacks 051G); that result is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05CG](https://stacks.math.columbia.edu/tag/05CG) | `Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 III 3.3 | `LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top` | more general |
| SGA | 3 VIB 6.2.2 | `LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top` | more general |
| SGA | 3 VIIB 0.3.7 | `LinearMap.bijective_of_isNilpotent_of_ker_le_smul_top` | partial |
| SGA | 5 XV 3.Lemma3 | `Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top` | (ii) flat ⇒ projective |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/Projective/NilpotentIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Module.tfae_flat_free_projective_of_isNilpotent_maximalIdeal`, `Stacks.Projective.FlatImpliesFree.free_of_flat_of_isNilpotent_maximalIdeal`, `Stacks.Projective.FlatImpliesFree.free_of_flat_of_isNilpotent_of_free_quotient`, `Stacks.Projective.FlatImpliesFree.solution`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 19 others belong to declarations left out.
