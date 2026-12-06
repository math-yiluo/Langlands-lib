# Stalkwise surjectivity under tensoring by modules

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.Stalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme, `pgerm` and `pstalkHom` are the additive maps for taking germs and applying a presheaf morphism on stalks. The lemmas describe restriction and composition, and `pgerm_eq_exists` realizes equality of representatives on a common smaller neighborhood.

`pstalkHom_whiskerLeft_surjective` proves that sectionwise tensoring by a presheaf of modules preserves surjectivity on the stalk at `x`. It lifts the second factor of each elementary tensor after restriction and uses tensor-product induction. `pstalkHom_toSheafify_bijective` gives stalkwise bijectivity of the sheafification unit via the underlying abelian-group presheaf.

`SurjStalk` records surjectivity for a scheme-module morphism at `x`. `SurjStalk.whiskerLeft` transports the presheaf result across sheafification, while `SurjStalk.whiskerRight` uses braiding. For any module `L` and degree-`n` homogeneous section `s`, `surjStalk_mulMap` assumes that `s : 𝟙_ ⟶ L ^⊗ n` is stalkwise surjective at `x` and deduces surjectivity there for multiplication `mulMap s m : L ^⊗ m ⟶ L ^⊗ (n + m)`, by induction on `m` with `SurjStalk.whiskerRight` at each step.

## References

Stacks Project, Tag 01CV, Tag 01CU, and Tag 05NA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/Stalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 27 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionProduct.mapFun_eq_pstalkHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
