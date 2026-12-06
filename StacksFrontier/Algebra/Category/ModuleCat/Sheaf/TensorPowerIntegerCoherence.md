# Coherent multiplication of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerIntegerCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site with weak sheafification of abelian groups and local equivalences detected by local bijectivity. For an invertible O-module L, `tensorPowerCoherence` chooses coherent multiplication data from its existence theorem, and `coherentMulIso` is its isomorphism `L^(⊗n) ⊗ L^(⊗m) ≅ L^(⊗(n + m))` for `n, m ∈ ℤ`.

`coherentMulIso_zero_left` and `coherentMulIso_zero_right` identify degree zero with the fixed unitors after reindexing, and `coherentMulIso_one_right` recovers the successor comparison after identifying `L^(⊗1)` with L. `coherentMulIso_assoc` and `coherentMulIso_comm` give associativity and commutativity with the fixed associator and braiding, including the necessary reindexings. Each law is the corresponding field of the chosen datum. The laws concern this multiplication, not any independently chosen family of tensor-power isomorphisms.

The module docstring also announces that a tensor power braids trivially with itself; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerIntegerCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorPower.tensorSheafBraiding_tensorPower_self`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
