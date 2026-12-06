# Cohomology over the whole space of a module sheaf is global abelian sheaf cohomology

Module `StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a topological space X (in one universe u), with the standing hypotheses of `Hgroup` and, for abelian sheaves, `HasExt` and injective resolutions. For a sheaf of R-modules F and n ∈ ℕ, `hgroupTopIsoSheafH` is an isomorphism of abelian groups between `Hgroup R ⊤ n F`, the n-th right derived functor of sections over X computed in sheaves of modules, and Mathlib's Ext-theoretic `Sheaf.H` of the underlying abelian sheaf in degree n; `hgroupTopAddEquivSheafH` is the same map as an additive equivalence. It composes `rightDerivedSectionsIsoCohomologyPresheaf` at the open ⊤ with `TerminalCohomology.h'IsoH`, ⊤ being terminal in the site of opens.

`isZero_hgroupTop_iff_subsingleton_sheafH` deduces that `Hgroup R ⊤ n F` is zero exactly when `Sheaf.H` is a subsingleton, and `isZero_schemeHgroupTop_iff_subsingleton_sheafH` specializes this to a module over a scheme, with R the structure sheaf `X.ringCatSheaf`.

The second factor is a chosen isomorphism, so nothing is claimed about degree 0. The module docstring also lists a consequence that every global class of the underlying abelian sheaf is zero, which is not in the file; it cites Tag 03FD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/GlobalSheafCohomologyComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ModuleComparison.eq_zero_sheafH_of_isZero_hgroupTop`, `Stacks.Cohomology.ModuleComparison.eq_zero_sheafH_of_isZero_schemeHgroupTop`, `Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH`, `Stacks.Cohomology.ModuleComparison.schemeHgroupTopIsoSheafH`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
