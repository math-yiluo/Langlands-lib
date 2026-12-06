# Čech cohomology of open covers

Module `StacksFrontier.AlgebraicGeometry.AffineVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`OpenCover X` is a family of opens of a topological space with a specified union. A refinement `V.Refines U` covers the same open and has every member of `V` contained in a member of `U`.

Given a sheaf of rings `R` and the products needed for Čech cochains, `cechFunctor` sends a sheaf of modules to the natural-number-indexed Čech complex of the underlying presheaf of abelian groups on a cover. `CechCohomologyIsZero` means that the homology of that complex in a specified degree is zero, and `HasVanishingHigherCech` imposes this in every positive degree on every cover in a specified set.

`IsCohomologyDeltaFunctor` is data for a given cohomological δ-functor on sheaves of modules: its degree-zero part is identified with sections over a chosen open, and each positive-degree part with the corresponding cohomology functor. This is a condition on a δ-functor, not a construction of one. The module docstring announces the vanishing of Tag 01EW from named hypotheses, with its dévissage and long-exact-sequence steps; none of these results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 16 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
