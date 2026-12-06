# The Milnor difference for an eventually constant tower

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.EventuallyConstantDifference`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a tower X : ℕ → D in a preadditive category with transition maps fₙ : Xₙ₊₁ → Xₙ, the Milnor difference `milnorDifference` is the endomorphism of ∏ X with n-th component πₙ − πₙ₊₁ ≫ fₙ. If the transitions are invertible from some index N onward, `isSplitEpi_milnorDifference` shows it is a split epimorphism. The right inverse comes from `exists_difference_section`: for any family pₙ : P ⟶ Xₙ the equations gₙ − gₙ₊₁ ≫ fₙ = pₙ have a solution. The proof is an induction on N: when all transitions are invertible, g is built upwards from g₀ = 0; the inductive step solves for the shifted tower and recovers g₀ = p₀ + g₁ ≫ f₀, so nothing is required of the maps below N. For a tower given as a functor ℕᵒᵖ ⥤ D, `isSplitEpi_milnorDifference_functor` is the same statement and `isZero_cokernel_milnorDifference_functor` gives a vanishing cokernel.

The module docstring also announces the vanishing of the cokernel for a tower given by its maps; the file has it only in the functor form.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/EventuallyConstantDifference.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.InverseSystem.isZero_cokernel_milnorDifference`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
