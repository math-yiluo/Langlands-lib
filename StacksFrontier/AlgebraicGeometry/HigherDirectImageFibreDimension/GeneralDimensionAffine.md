# Coherent cohomology above the fibre dimension over a Noetherian ring

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageFibreDimension.GeneralDimensionAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations live in the namespace `Stacks.AlgebraicGeometry.FibreDimension`. Let `A : Type u` be a Noetherian ring, `f : X ⟶ Spec A` proper with `X : Scheme.{u}`, every fibre satisfying `topologicalKrullDim (f.fiber s) ≤ d`, `F : X.Modules` coherent and `p : ℕ` with `d < p`.

`top_le_smul_top_cohomologyOverBase`: for every maximal ideal `𝔪` of `A`, the `A`-module `Hᵖ(X, F)` (`cohomologyOverBase A f p F`) satisfies `⊤ ≤ 𝔪 • ⊤`. Each `Hᵖ(X, F / 𝔪ⁿ F)` vanishes, since the fibres have dimension at most `d`; a uniform bound (Tag 02OB, from Tag 02O8) gives `c` with the kernel of `Hᵖ(X, F) ⟶ Hᵖ(X, F / 𝔪ⁿ F)` inside `𝔪ⁿ⁻ᶜ Hᵖ(X, F)` for `n ≥ c`, and at `n = c + 1` the kernel is the whole module.

`isZero_rightDerived_moduleGlobalSections_of_forall_fiber_dim_le`: `Hᵖ(X, F)`, the `p`-th right derived functor of `moduleGlobalSections X` at `F`, is zero. The module is finite over `A` by properness. If it were nonzero, a maximal ideal containing its annihilator would contradict Nakayama's lemma.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageFibreDimension/GeneralDimensionAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
