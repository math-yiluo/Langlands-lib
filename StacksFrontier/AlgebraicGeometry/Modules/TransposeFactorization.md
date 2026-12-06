# Compatibility of adjunction transposes with factorization

Module `StacksFrontier.AlgebraicGeometry.Modules.TransposeFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes f, a transpose is taken along the adjunction f^* ⊣ f_* (`pullbackPushforwardAdjunction f`), in the inverse direction: a map M ⟶ f_* N gives a map f^* M ⟶ N. For equal morphisms h : f = g, `conjugateEquiv_pullbackCongr_inv` identifies the conjugate of the inverse of the pullback comparison `pullbackCongr h` with the pushforward comparison `pushforwardCongr h`; it is proved by substituting the equality and applying `conjugateEquiv_id`. `homEquiv_symm_pushforwardCongr` deduces, by `CategoryTheory.homEquiv_symm_conjugateEquiv`, that for u : M ⟶ f_* N the transpose along g of u followed by the pushforward comparison is the transpose along f of u preceded by the pullback comparison.

`homEquiv_symm_pushforwardComp` likewise compares, for morphisms a, b and u : M ⟶ (a ≫ b)_* N, the transpose along the composite adjunction of the two adjunctions of b and a (of u followed by `pushforwardComp a b`) with the transpose along the adjunction of a ≫ b (preceded by `pullbackComp a b`); the conjugate it uses is `Stacks.ModuleSkyscraper.conjugateEquiv_pullbackComp_hom`.

`homEquiv_symm_comp_eq` combines the two: for a commuting square a ≫ b = c ≫ e with common source W and target Z, and u : M ⟶ b_* a_* V, the transpose of u along the composite adjunction of b and a equals the transpose along the composite adjunction of e and c of u followed by the comparisons `pushforwardComp a b`, `pushforwardCongr`, `pushforwardComp c e`, preceded by the comparisons `pullbackComp a b`, `pullbackCongr`, `pullbackComp c e`. Both sides are read through the adjunction of the common composite, so no adjunction is rewritten along the equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/TransposeFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
