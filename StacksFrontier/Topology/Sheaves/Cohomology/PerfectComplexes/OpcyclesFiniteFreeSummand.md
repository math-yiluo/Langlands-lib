# A flat module of finite presentation is locally a finite free summand on the open subspace

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.OpcyclesFiniteFreeSummand`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u.

`exists_isDirectSummandOfFiniteFree_restrict_of_isFlat`: if a sheaf of 𝒪_X-modules M is of finite presentation and flat, then every point x has an open neighbourhood V such that the restriction of M to the open subspace V is a direct summand of a finite free module 𝒪_V^{⊕n} (`IsDirectSummandOfFiniteFree`). This is Tag 08BL in the form used by Tag 08CP. The imported form of 08BL gives a retraction against a free module over the restriction of 𝒪_X to the slice site over V; `equivRestrictFreeIso X V n` carries it to the open subspace, being an isomorphism between the image of the free module on `ULift (Fin n)` under the slice-to-subspace equivalence `sheafOfModulesEquivRestrict X V` and `finiteFree` of rank n on V.

The finite presentation hypothesis is an instance argument, and flatness is stated for the structure sheaf `X.sheaf`. The module docstring also cites Tag 08C5.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/OpcyclesFiniteFreeSummand.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
