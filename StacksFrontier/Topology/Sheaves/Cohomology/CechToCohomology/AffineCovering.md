# Module-valued and group-valued cohomology over an open vanish together

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.AffineCovering`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (X, 𝒪) be a ringed space, with `HasSheafify` and `WEqualsLocallyBijective` for sheaves of abelian groups on X and enough injective sheaves of 𝒪-modules. For an open V, n ∈ ℕ and a sheaf of 𝒪-modules F, `isZero_rightDerived_evaluation_iff_isZero_Hgroup` proves that the n-th right derived functor of `SheafOfModules.evaluation` at V, with values in 𝒪(V)-modules, vanishes on F if and only if `Hgroup O V n F` does, the value at F of the n-th right derived functor of the abelian-group-valued sections Γ(V, −).

The proof uses `rightDerivedEvaluationForgetIso` (Tag 01F1 (1)), which identifies the underlying abelian group of the first with the second; the forgetful functor from 𝒪(V)-modules to abelian groups is additive, so it preserves zero objects, and faithful, so it reflects them.

The module docstring announces that a covering of an open of a scheme whose finite intersections are affine computes the cohomology of a quasi-coherent module, and a group-valued form of the Čech comparison; the file holds neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/AffineCovering.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.CechAcyclic.isIso_cechCohomologyToCohomology_app_of_isAffineOpen`, `Stacks.Cohomology.CechAcyclic.isIso_cechCohomologyToCohomology_app_of_isZero_Hgroup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
