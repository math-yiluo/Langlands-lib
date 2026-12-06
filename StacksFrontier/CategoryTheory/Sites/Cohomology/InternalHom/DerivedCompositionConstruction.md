# Computing derived Hom composition on a K-flat test complex

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCompositionConstruction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file works with a derived tensor product datum `T` and a derived internal Hom datum `Hd` on a ringed site, under sheafification of abelian sheaves with `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable, and existence of all total tensor complexes; the two `derivedSheafHomMap` identities below need only `Hd`.

`derivedSheafHomComposition_kFlatModel` assumes K-injective complexes `J`, `I`, a K-flat complex `H`, and any morphism `f : H ⟶ SheafHom(K, J)`. Derived composition `derivedSheafHomComposition`, restricted along `Q f` followed by the inverse comparison into `RSheafHom(QK, QJ)` and followed by the comparison `RSheafHom(QK, QI) ≅ Q(SheafHom(K, I))`, equals the derived evaluation source comparison followed by the classes of `tensorTotalMap (𝟙) f` and of the ordinary composition map `compositionMap X K J I`. No quasi-isomorphism assumption on `f` is needed.

The proof first replaces derived composition by its K-injective model (`derivedSheafHomComposition_eq_onKInjectiveModel`). It factors the tensor maps one variable at a time and uses naturality of the tensor-to-complex map `toTensor` and the total tensor comparison to identify the ordinary cochain composite. The map identities `derivedSheafHomMap_id_left`, `derivedSheafHomMap_id_right`, `derivedTensorMap_id_left`, and `derivedTensorMap_id_right` read the one-variable action of each bifunctor.

The module docstring also announces the structure recording the data of Stacks 0A98 and its construction; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionConstruction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 5 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.comp`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.comparison`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.ctorIdx`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.dinatural_middle`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.mk`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.natural_source`, `AlgebraicGeometry.RingedSite.DerivedSheafHomComposition.natural_target`, `AlgebraicGeometry.RingedSite.derivedSheafHomCompositionConstruction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
