# Descending dévissage for a δ-functor

Module `StacksFrontier.AlgebraicGeometry.HighTwistDevissage.Descending`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be a cohomological δ-functor from an abelian category to a preadditive category. `Stacks.HighTwistDevissage.isZero_obj_of_shortExact_of_isZero` gives Dⁿ(X₃) = 0 for a short exact sequence 0 → X₁ → X₂ → X₃ → 0 if Dⁿ(X₂)=0 and Dⁿ⁺¹(X₁)=0, since the connecting map is both monic and zero.

For a class P and endofunctors T_d preserving zero morphisms, suppose D vanishes above e on T_d X for all X in P and d ∈ ℤ. Assume each X in P is the last term of a short complex whose first term is in P and whose every twist is short exact, with middle term acyclic for D in positive degrees for sufficiently large d. `exists_isZero_obj_twist_of_descending_devissage` shows eventual vanishing on T_d X in each positive degree. It is `exists_isZero_obj_twist_of_descending_devissage_of_lt` at k = e + 1, an induction on k proving the conclusion for every positive degree p with e < p + k, so that it descends one degree per step from the bound e; the threshold is the larger of the one for the middle term and the threshold at one higher degree for the first term. The untwisted form, vanishing on P in every positive degree as announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HighTwistDevissage/Descending.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.HighTwistDevissage.isZero_obj_of_descending_devissage`, `Stacks.HighTwistDevissage.isZero_obj_of_descending_devissage_of_lt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
