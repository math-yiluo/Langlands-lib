# Rigidity of the degree-one twist

Module `StacksFrontier.AlgebraicGeometry.TwistRigidityDegreeOne.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let α n : 𝒪(n) ⟶ 𝒪(n) be a family of endomorphisms of the twists on `Proj 𝒜`. `eq_id` (on sections, `app_eq_self`): if at every point of `Proj 𝒜` some g ∈ `𝒜 1` does not lie in the point's prime and α 1 fixes the global section `degreeSection 𝒜 1 g`, then α 1 is the identity. The local step `app_eq_self_of_le_basicOpen`: on an open inside D₊(g), that section trivializes 𝒪(1) (Tag 01MS), so fixing it forces α 1 to fix every local section by 𝒪-linearity. The charts cover and the local identities give the global identity. No multiplicativity of the family is assumed.

`exists_degreeOne_notMem_of_adjoin_eq_top` derives the nonvanishing part of the hypothesis from generation in degree one. `eq_id_of_generates` is the version in which α fixes the sections attached to the images of a graded ring homomorphism ψ : ℬ →+*ᵍ 𝒜 that generates `𝒜` pointwise, still assuming a nonvanishing degree-one element of `𝒜` at every point (`hdeg`). `eq_id_res` applies it, for a nested pair U ≤ V of affine opens of the base of a sheaf of graded algebras A, to restriction of homogeneous sections from V to U, with the hypothesis `hdeg` on `A.grading U`. The module docstring also lists a corollary of `eq_id` for rings generated in degree one that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistRigidityDegreeOne/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistRigidityDegreeOne.eq_id_of_adjoin_eq_top`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
