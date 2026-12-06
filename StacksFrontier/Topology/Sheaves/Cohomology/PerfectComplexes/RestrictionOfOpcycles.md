# Restriction to an open subspace commutes with the opcycles

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.RestrictionOfOpcycles`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and modules share one universe u, U an open of X and P a ℤ-indexed cochain complex of 𝒪_X-modules. Restriction to the open subspace U is exact (Tag 08C9); right exactness holds because restriction is a left adjoint, and left exactness is a lemma of an imported file, made a local instance. Hence `restrictOpcyclesIso P U k`: the degree-k opcycles of the restricted complex P|_U is isomorphic to the restriction to U of the degree-k opcycles Coker(P^{k−1} → Pᵏ) of P, an instance of Mathlib's `ShortComplex.mapOpcyclesIso`. `isDirectSummandOfFiniteFree_opcycles_restrictComplex` transports along this isomorphism: if the restriction of the opcycles of P is a direct summand of a finite free module, so are the opcycles of P|_U. The module docstring places this between Tag 08BL and the truncation criterion of Tag 08CP.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RestrictionOfOpcycles.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
