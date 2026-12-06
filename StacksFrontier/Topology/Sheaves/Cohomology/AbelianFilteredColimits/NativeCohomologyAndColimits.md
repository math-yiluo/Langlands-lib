# Native cohomology of abelian sheaves as right-derived sections

Module `StacksFrontier.Topology.Sheaves.Cohomology.AbelianFilteredColimits.NativeCohomologyAndColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X : Type u be a topological space for which sheafification of presheaves of abelian groups (`AddCommGrpCat.{u}`) on the site of opens exists, and U an open of X. In `Stacks.Cohomology.AbelianColimit`:

- `abSections U` is the functor Γ(U, –) on sheaves of abelian groups, `sheafSections` evaluated at U. The instance `preservesFiniteLimits_abSections` makes it left exact: it is the inclusion into presheaves followed by evaluation at U.
- `H'functor U q` is Mathlib's cohomology `Sheaf.H' F q U` as a functor of F: `Sheaf.cohomologyPresheafFunctor` in degree q followed by evaluation at U.
- `nonempty_H'functor_iso_rightDerived`: `H'functor U q` is isomorphic to the right-derived functor R^qΓ(U, –), `(abSections U).rightDerived q`. It applies `ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived` to the corepresentation `evaluationRepresentation` of sections over U. Only the existence of an isomorphism is asserted.

The module docstring announces the δ-functor of right-derived sections and, given a vanishing input, the commutation of cohomology over a quasi-compact open with filtered colimits of abelian sheaves (Tag 01FF); none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/NativeCohomologyAndColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 4 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AbelianColimit.H'functor_eq_extFunctorObj`, `Stacks.Cohomology.AbelianColimit.H'functor_obj`, `Stacks.Cohomology.AbelianColimit.cohomologyDeltaFunctor`, `Stacks.Cohomology.AbelianColimit.cohomologyDeltaFunctor_functor`, `Stacks.Cohomology.AbelianColimit.cohomologyDeltaFunctor_isUniversal`, `Stacks.Cohomology.AbelianColimit.freeOfOpen`, `Stacks.Cohomology.AbelianColimit.isIso_colimit_post_H'functor_of_isCompact`, `Stacks.Cohomology.AbelianColimit.isIso_colimit_post_rightDerived_of_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
