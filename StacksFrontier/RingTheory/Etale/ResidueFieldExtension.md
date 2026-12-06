# Realizing a separable residue-field extension by an étale algebra

Module `StacksFrontier.RingTheory.Etale.ResidueFieldExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let p be a prime of a commutative ring R and L a finite separable extension of κ(p). The theorem `Algebra.exists_etale_liesOver_residueFieldRingEquiv` gives an étale R-algebra R′, a prime p′ over p, and an isomorphism κ(p′) ≅ L identifying the induced map from κ(p) with the given inclusion. The compatibility is an equality of ring maps, not only an abstract field isomorphism. The theorem is `Stacks.Etale.ResidueFieldRealization.solution`, which states the same.

The proof (`Stacks.Etale.ResidueFieldRealization.exists_monic_aeval_eq_zero_and_adjoin_eq_top` and `exists_isUnit_and_scaleRoots_mem_lifts`) chooses a primitive element, clears the denominators of its monic minimal polynomial by scaling its roots by a nonzero scalar, and lifts the resulting monic polynomial f to R. The derivative at the rescaled element is still a unit by `scaleRoots_aeval_derivative_mul`. Evaluating the standard étale presentation with f′ inverted gives a map to L; its kernel is p′, and the induced residue-field map is onto because its image contains κ(p) and the primitive element. The statement only asserts étaleness. Separately, `map_algebraMap_eq_map_maximalIdeal` compares the extended ideals of p and of the maximal ideal of Rₚ in any compatible Rₚ-algebra: `p` and the maximal ideal of `Rₚ` generate the same ideal.

The later module docstrings describe the fibre ideal and residue field at a prime where a map is étale or unramified (Tags 00U4 and 00UW); those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00UD](https://stacks.math.columbia.edu/tag/00UD) | `exists_etale_liesOver_residueFieldRingEquiv` | The isomorphism of extensions `κ(p')/κ(p) ≅ κ(p) ⊂ L` is pinned as a ring isomorphism `e : κ(p') ≃+* L` with `e ∘ Ideal.ResidueField.map p p' (algebraMap R R') = algebraMap κ(p) L`. Only `Algebra.Etale R R'` is asserted, as in the source's statement; that `R'` may be taken standard étale is Proposition 00UE. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 XIV 3.4 | `exists_etale_liesOver_residueFieldRingEquiv` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Etale/ResidueFieldExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 6 are kept. The 7 left out are not needed by the results for which the extract is made: `Algebra.IsEtaleAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField`, `Algebra.map_eq_maximalIdeal_and_finite_isSeparable_of_unramified_away`, `Stacks.Etale.ResidueFieldRealization.exists_finite_isSeparable_splits`, `Stacks.Etale.ResidueFieldRealization.exists_pow_mem_range_of_splits`, `Stacks.Etale.ResidueFieldRealization.mem_range_of_eval_map_eq_zero`, `Stacks.Etale.SeparableResidueAtPrime.IsUnramifiedAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField`, `Stacks.Etale.SeparableResidueAtPrime.solution`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
