# A derived application square with a resolved source factor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedApplicationArbitrarySource`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file works on a ringed site with sheafification of abelian sheaves, `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and existence of all total tensor complexes.

`curryHomEquiv_homMap_source` moves precomposition in the inner Hom source to the tensor factor: for `v : B' ⟶ B`, the transpose of `homMap X v (𝟙 C) : SheafHom(B, C) ⟶ SheafHom(B', C)` is `1 ⊗ v` followed by `cochainEvaluation X B C`, as checked on homogeneous local tensors.

For `f : A ⟶ SheafHom(B, C)` and a morphism `σ : Q(SheafHom(B, C)) ⟶ RSheafHom(QB, QC)`, `derivedApplication_curryingSquare_toTensor` proves `Q f ▷ QB ≫ σ ▷ QB ≫ ε = toTensor A B ≫ Q(curryHomEquiv f)`, where `ε` is `derivedCurryHomEquiv` at the identity and `toTensor` is the canonical map of `canonicalDerivedTensorProduct X` from the derived tensor product to the ordinary total tensor complex. The theorem assumes a K-flat complex `B'` with a quasi-isomorphism `v : B' ⟶ B` and a morphism `σ'` for `B'`. It requires the naturality `hnat` of `σ`, `σ'` along `v`, and the compatibility `hσ'` of `σ'` with the class `precomposedHomComparisonClass` built from the K-flat resolution `kFlatHomResolution X B' C`.

After precomposing with the derived tensor of `Q v`, the proof uses the K-flat case `derivedApplication_curryingSquare` at `B'`, the dinaturality of `derivedCurryHomEquiv`, source naturality of `curryHomEquiv`, and the naturality of `toTensor`. That precomposition is invertible, so it cancels. No K-flatness of `B` itself is required, but the hypotheses on `σ` and `σ'` remain assumptions.

The module docstring also announces the special case `A = SheafHom(B, C)`, `f = 𝟙`; it is not stated in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedApplicationArbitrarySource.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedApplication_eq_cochainEvaluation_toTensor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
