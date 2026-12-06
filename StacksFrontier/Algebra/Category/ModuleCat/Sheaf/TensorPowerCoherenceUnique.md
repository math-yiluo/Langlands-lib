# Uniqueness of coherent multiplication of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherenceUnique`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site with weak sheafification of abelian groups and local equivalences detected by local bijectivity. For an invertible O-module L (`Stacks.SheafOfModules.IsInvertible`), `TensorPowerCoherence.mulIso_eq` says that any two coherence data `c c' : TensorPowerCoherence O hO L` (multiplication isomorphisms with unit, associativity and commutativity normalisations) induce the same isomorphisms `L^(⊗n) ⊗ L^(⊗m) ≅ L^(⊗(n + m))` for all integers `n, m`. Thus `coherentMulIso_eq` identifies the multiplication of any such datum with the chosen coherent multiplication `coherentMulIso`.

The proof is an induction on the right degree. The two data agree in right degrees 0 and 1 by their normalizations (`mulIso_zero_right_eq`, `mulIso_one_right_eq`). Associativity with a final factor of degree 1 gives the increasing and decreasing steps (`mulIso_succ_right_eq`, `mulIso_pred_right_eq`), with `iso_cancel_left` and `iso_cancel_right` cancelling isomorphisms composed on either side. In the decreasing step, `tensorSheafMapIso_refl_right_eq_map` identifies tensoring an isomorphism with the identity as functorial right tensoring; `iso_eq_of_tensorSheafMapIso_refl_right` cancels it by faithfulness of the tensor equivalence. The proof of uniqueness needs neither the commutativity law nor the left unit law.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCoherenceUnique.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
