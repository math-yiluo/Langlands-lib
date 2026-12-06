# A finite projective module of rank one is invertible

Module `StacksFrontier.Algebra.Module.Projective.Invertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite projective module M over a commutative ring R, `dual_baseChange_isLocalized` identifies scalar extension of the dual with the dual after localization. Suppose M has rank one at every prime. At a maximal ideal P its localization is finite free of rank one, giving `local_invertible_of_rankAtStalk_one`. The isomorphism `local_eval_equiv` of the localization of `Dual M ⊗ M` at P with Rₚ sends a ⊗ (f ⊗ m) to a · f(m) (`local_eval_equiv_tmul`). Consequently `invertible_of_finite_projective_rankAtStalk_one` proves invertibility of M in the sense of Mathlib's `Module.Invertible` (bijectivity of evaluation `Dual M ⊗ M → R`) by testing it at all maximal ideals. Finite projectivity and the rank condition are both hypotheses. The module docstring also announces the library's predicates of invertible and trivial modules, the equivalence of the descriptions of invertibility and the Picard group of a factorial ring; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `Module.IsInvertibleModule`, `Module.IsTrivialInvertibleModule`, `Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse`, `Module.isInvertibleModule_iff_invertible`, `lTensor_bijective`, `selfDualEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
