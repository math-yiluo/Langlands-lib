# Global cohomology groups under a closed immersion

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.GlobalSheafCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion of schemes v : Z → X and a sheaf G of 𝒪_Z-modules, `hgroupPushforwardIso` gives Hⁿ(Z, G) ≅ Hⁿ(X, v_*G) as abelian groups for every n ≥ 0, where Hⁿ is the library's `Hgroup`, the right derived functor of sections over the whole space. It compares abelian-group-valued cohomology with module-valued derived global sections, applies the module cohomology comparison along v and forgets the scalar action. `isZero_hgroup_iff_pushforward` transfers vanishing across the isomorphism. Coherence and properness are not assumptions.

The module docstring also announces the same statements for Mathlib's `Ext`-theoretic sheaf cohomology `CategoryTheory.Sheaf.H`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/GlobalSheafCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.ClosedImmersion.eq_zero_sheafH_pushforward`, `Stacks.Cohomology.ClosedImmersion.sheafHAddEquivPushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
