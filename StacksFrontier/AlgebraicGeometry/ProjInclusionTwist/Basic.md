# The twisting-sheaf comparison for a relative Proj inclusion

Module `StacksFrontier.AlgebraicGeometry.ProjInclusionTwist.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A : SheafGradedAlgebra S` be a sheaf of graded algebras on a scheme `S`, let `U ≤ V` be affine opens of `S`, and let `i = projInclusionMap A U V h hU hV : Proj A(U) ⟶ Proj A(V)` be the relative Proj inclusion. For every `n : ℤ`, `projInclusionTwistIso` is an isomorphism `i^*𝒪_{Proj A(V)}(n) ≅ 𝒪_{Proj A(U)}(n)`, and `projInclusionTwistMap` is its forward morphism (`projInclusionTwistIso_hom`).

The isomorphism is a composite of six named isomorphisms `twistFactor₁`, …, `twistFactor₆`: congruence and pseudofunctoriality (`pullbackCongr`, `pullbackComp`) for a factorization of `i`; the pullback of the twist map of the graded restriction `A(V) → A(U)`, an isomorphism by `TwistBaseChange.isIso_projMapData_twistMap_res_of_le_opens`; then `pullbackComp` for the open-domain inclusion, `pullbackCongr` for the resulting identity on `Proj A(U)`, and `pullbackId`. The lemmas `twistFactor₁_hom`, …, `twistFactor₆_hom` identify the forward morphism of each factor, and `projInclusionTwistMap_eq` and `projInclusionTwistMap_eq_split` write the comparison map as the six-fold composite with `≫`, unbracketed and split after the third factor. They are proved by applying `Iso.symm_hom`, `Iso.app_inv`, `Functor.mapIso_hom` and similar lemmas factor by factor and composing with `trans₆_hom` and `comp_congr`, never by `rfl` at these types.

The module docstring and the docstring of `projInclusionTwistMap_eq_split` name a separate invertibility theorem and a reassociation lemma; neither is in the file (the split form is proved by `simp only [Category.assoc]`), and invertibility is carried by `projInclusionTwistIso` itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInclusionTwist/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 28 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjInclusionTwist.comp₃_comp`, `Stacks.AlgebraicGeometry.ProjInclusionTwist.isIso_projInclusionTwistMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
