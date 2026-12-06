# Dimension drop in a proper closed subset

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyPrincipal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let V be closed in a topological space and properly contained in an irreducible subset C. The lemma `succ_le_topologicalKrullDim_of_ssubset` says that each strict chain of irreducible closed subsets of V of length ℓ gives ℓ + 1 ≤ dim C. The inclusion transports the chain into C, where the entire irreducible space C can be appended as a strict last term.

Consequently `topologicalKrullDim_le_pred_of_ssubset` gives dim V ≤ n - 1 if dim C ≤ n for n ∈ ℕ. Both dimensions are those of the subspaces; subtraction on the right is natural-number subtraction.

The module docstring is about locally principal closed subschemes and their generic points; of the results it lists, the file contains only these two lemmas.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/LocallyPrincipal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `Set.eq_sUnion_irreducibleComponents_of_forall`, `Stacks.Divisors.closure_asFiber_mem_irreducibleComponents_of_isLocallyPrincipal`, `Stacks.Divisors.eq_of_specializes_of_isLocallyPrincipal`, `Stacks.Divisors.ringKrullDim_stalk_le_one_of_isLocallyPrincipal`, `closure_singleton_mem_irreducibleComponents_of_forall_specializes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
