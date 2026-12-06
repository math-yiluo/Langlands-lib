# Eventual cohomology vanishing by descending dévissage

Module `StacksFrontier.AlgebraicGeometry.HighTwistDevissage.Cohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space and U an open; R-modules have enough injectives, and sheafification instances for abelian groups are assumed.

- `Stacks.HighTwistDevissage.isZero_hgroup_iff_isZero_functor_obj`: for a cohomology δ-functor D over U (`IsCohomologyDeltaFunctor`) and p > 0, the degree-p part of D vanishes on F exactly when Hᵖ(U, F) does.
- `Stacks.HighTwistDevissage.exists_isZero_hgroup_twist_of_descending_devissage`: with derived categories available, fix a class P of R-modules and endofunctors T_d (d ∈ ℤ) preserving zero morphisms. Assume Hᵖ(U, T_d F) = 0 for F in P, all d and all p > e, and that each F in P ends a short complex, first term in P, short exact after every T_d, whose middle term G has Hᵐ(U, T_d G) = 0 for m > 0 and d large. Then for F in P and p > 0, Hᵖ(U, T_d F) = 0 for all sufficiently large d.

The proof applies the abstract twisted descending induction to the right derived δ-functor of sections, translating through the first result. The untwisted forms the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HighTwistDevissage/Cohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.HighTwistDevissage.isZero_hgroup_of_descending_devissage`, `Stacks.HighTwistDevissage.isZero_hgroup_of_descending_devissage_of_deltaFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
