# Identifying base functions on an affine Proj chart

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.BaseSectionDictionary`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf of graded algebras over a scheme S whose top open is affine (`hS`). `projStructureHom_eq` says, by definition, that the structure morphism `projStructureHom A hS` of the Proj of the global sections is `Proj.toSpecZero` followed by Spec of the degree-zero structure map `strZeroSheaf A ⊤` and `hS.fromSpec`. `toSpecZero_appLE_basicOpen`: for q homogeneous of positive degree, the ring map of `Proj.toSpecZero` from Γ(Spec A₀, ⊤) to the sections over D₊(q) is `Scheme.ΓSpecIso`, then `fromZeroRingHom`, then `Proj.awayToSection`. Smaller lemmas (`appTop_eq_appLE`, `appLE_congr`, `fromSpec_appLE_top`, the alias `ι_appLE_top`) handle `appLE` on top opens.

For a morphism `α : X ⟶ Proj` and an open W of X inside α⁻¹(D₊(q)), q of positive degree, `appLE_top_eq` computes the ring map of `α ≫ projStructureHom A hS` from Γ(S, ⊤) to Γ(X, W): the degree-zero structure map, then the inclusion of degree-zero constants into A₍q₎, `Proj.awayToSection` and the ring map of α. `pullbackAway_algebraMap_strZeroSheaf` restates this for any f with `α ≫ projStructureHom A hS = f`: the pullback along α of the constant attached to r ∈ Γ(S, ⊤) is the image of r under f. `pullbackAway_algebraMap_mem_range`: if moreover the degree-zero structure map is surjective, the pullback of every degree-zero constant lies in the image of Γ(S, ⊤) under f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/BaseSectionDictionary.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
