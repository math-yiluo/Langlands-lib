# Inverse and direct image of sheaves of commutative rings

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposCommRingImageAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Φ : Sh(D,K) ⥤ Sh(C,J) be a finite-product-preserving functor of sheaves of sets. In `Stacks.Sheaves.ToposPullback`, `pullbackCommRingSheafFunctor` applies Φ to sheaves of commutative rings, with object and map operations `pullbackCommRingSheaf` and `pullbackCommRingSheafMap`. The ring operations are transported through Φ, which preserves finite products, and the sheaf condition is reflected along the forgetful functor to sheaves of rings. The latter functor is fully faithful on sheaves (`fullyFaithfulForgetCommRingSheaf`), giving the maps and `forgetCommRingSheafCompPullbackIso` with identity components.

For a continuous functor G : C ⥤ D and equal universes of sections, `restrictionCommRingIso` compares this construction for restriction on sheaves of sets with direct restriction of commutative-ring sheaves. It is the identity on sections (`restrictionCommRingIso_hom_forget`) and is natural in the ring sheaf (`restrictionCommRingIso_naturality`).

For a morphism of topoi f, `inverseImageCommRingFunctor f` and `pushforwardCommRingFunctor f` are `pullbackCommRingSheafFunctor` applied to the inverse and the direct image of f on sheaves of sets, and `Stacks.Sheaves.ToposPushforward.commRingImageAdjunction` gives `inverseImageCommRingFunctor f ⊣ pushforwardCommRingFunctor f` by restricting the ring-valued adjunction along the fully faithful inclusions ([00YV](https://stacks.math.columbia.edu/tag/00YV), commutative rings). These constructions use sheaf-composition hypotheses for forgetting rings to sets and commutative rings to rings; the sectionwise identity lemmas after forgetting directly to sets use the corresponding commutative-ring-to-set hypotheses. The module docstring also lists a lemma identifying the underlying sheaf of rings of the inverse image with the inverse image of the underlying sheaf of rings; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposCommRingImageAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 19 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.ToposPullback.forgetCommRingSheaf_pullbackCommRingSheaf`, `Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
