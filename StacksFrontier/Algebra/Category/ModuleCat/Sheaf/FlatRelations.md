# Single and finite systems of local relation factorizations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatRelations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a sheaf of modules over a sheaf O of commutative rings on (C,J), with sections in a universe w independent of those of the site. In `Stacks.SheafOfModules`, `LocallyFactorsRelations` takes an n × m matrix A and n sections sᵢ over U. It asks for a covering sieve of U on each arrow V ⟶ U of which the sections sᵢ|ᵥ are linear combinations Σₖ Bₖᵢ tₖ of a finite family tₖ, with B(A|ᵥ) = 0. The number of generators and the matrix may depend on the arrow. The global predicates `HasLocalSingleRelationFactorizations` and `HasLocalFiniteRelationFactorizations` quantify over all objects and all such relations, with one column and any finite number of columns respectively.

The theorem `hasLocalSingleRelationFactorizations_iff_finite` identifies the two predicates. The nontrivial implication is `LocallyFactorsRelations.of_hasLocalSingleRelationFactorizations`, by induction on m. For m = 0 the identity matrix on the whole object works (`restrict_eq_sum_single_smul`). Otherwise factor the last relation on a covering sieve, apply induction to the induced remaining relations among the new generators, then compose the coefficient matrices and bind the covering sieves. The reverse implication specializes to one column. Both theorems assume that forgetting commutativity of rings preserves the sheaf condition.

The matrix identities `sum_sum_mul_smul`, `smul_sum_smul_eq` and `sum_sum_mul_mul` are stated over a plain ring, the first and last with an explicit commutativity hypothesis, which `ringSheaf_mul_comm` supplies for the sections of O. The lemmas `ringSheaf_map_comp_apply` and `sum_smul_restrict_eq_zero` say that restriction is functorial on sections of O and carries a relation to the relation among the restricted sections.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FC](https://stacks.math.columbia.edu/tag/08FC) | `hasLocalSingleRelationFactorizations_iff_finite` | parts (2) and (3) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatRelations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
