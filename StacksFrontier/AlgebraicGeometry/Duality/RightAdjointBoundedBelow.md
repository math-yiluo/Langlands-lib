# A lower bound for right adjoints to derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointBoundedBelow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism along which derived pushforward preserves quasi-coherence of cohomology, with the derived categories any models `HasDerivedCategory.{w}`. Suppose the restriction Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y) has a right adjoint a, given with its adjunction, and that for one integer N, Rf_*E lies in degrees ≤ b + N whenever E has quasi-coherent cohomology and lies in degrees ≤ b. `isGE_rightAdjoint_obj` shows that K in degrees ≥ c implies a(K) in degrees ≥ c − N.

`isQuasicoherent_homology_truncLE` preserves quasi-coherence of cohomology under the truncation τ_{≤d}, using that the cohomology is unchanged up to d and zero above. Truncate a(K) at d = c − N − 1; its pushforward lies in degrees ≤ c − 1, so every map from that pushforward to K is zero. Adjunction makes the truncation map τ_{≤d}a(K) ⟶ a(K) zero, and since every map into a(K) from an object in degrees ≤ d factors through it, the orthogonality criterion of the t-structure gives the lower bound. Existence of the adjoint and the uniform bound are both hypotheses.

The module docstring also announces two results at `HasDerivedCategory.standard`, with the bound supplied by Tag 08D5 and the bounded-below consequence; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointBoundedBelow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.exists_isGE_rightAdjoint_obj`, `Stacks.Duality.isBoundedBelow_rightAdjoint_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
