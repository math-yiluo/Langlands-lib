# The Čech-to-cohomology criterion on a basis, as a property of a space

Module `StacksFrontier.Topology.Sheaves.Cohomology.AbelianFilteredColimits.FromCechVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one definition. For X : Type u with sheafification of abelian sheaves available, `Stacks.Cohomology.AbelianColimit.CechToCohomologyOnBasis X` is the proposition stating Tag 01EW for sheaves of abelian groups on X. Let F be such a sheaf, B a basis of opens and Cov a set of open covers (`Stacks.Cohomology.Basis.OpenCover`, index types in `Type u`) each covering a member of B, with its members and all their nonempty finite intersections in B. Suppose every open cover of a member V of B is refined by a cover of V in Cov, and the Čech complex `cechComplexFunctor` of F for every cover in Cov has zero homology in positive degrees. Then Mathlib's `Sheaf.H' F n V` vanishes for every V ∈ B and n > 0.

The file does not prove this property; it is a hypothesis to be assumed. The module docstring announces two results under it, on filtered colimits of injective abelian sheaves and on cohomology over quasi-compact opens (Tag 01FF); neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/FromCechVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AbelianColimit.isIso_colimit_post_H'functor_of_cechToCohomology`, `Stacks.Cohomology.AbelianColimit.isZero_H'_succ_colimit_of_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
