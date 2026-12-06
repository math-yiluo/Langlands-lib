# The opcycles of a strictly perfect complex are of finite presentation

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.OpcyclesFinitePresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u. `isFinitePresentation_of_isDirectSummandOfFiniteFree` proves that a direct summand of a finite free 𝒪_X-module is of finite presentation, by a presentation built from a retraction of a free module. Hence `isFinitePresentation_X`: every term of a strictly perfect complex P is of finite presentation. `isFinitePresentation_opcycles` deduces that for every a ∈ ℤ the opcycles of P in degree a, Coker(P^{a−1} → Pᵃ), is of finite presentation, since a cokernel of a map between modules of finite presentation is of finite presentation by a lemma of an imported file.

The module docstring cites Tags 08CP, 08BL and 0H96.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/OpcyclesFinitePresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
