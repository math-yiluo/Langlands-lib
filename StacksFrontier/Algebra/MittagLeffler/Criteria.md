# Directed-system and finite free tests for Mittag-Leffler modules

Module `StacksFrontier.Algebra.MittagLeffler.Criteria`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R : Type u` be a commutative ring which is `w`-small, `J : Type w` a nonempty directed preorder, `F : J ⥤ ModuleCat.{w} R` a diagram of finitely presented modules and `c` a colimit cocone on `F`. Write `f ⊗ id_T` for `f.hom.rTensor T`; all modules below lie in `ModuleCat.{w} R`. `CategoryTheory.Functor.tfae_isMittagLefflerSystem`, also stated as `Stacks.MittagLeffler.SystemCriterion.solution`, proves that the following are equivalent:
1. every map `f : P ⟶ c.pt` from a finitely presented `P` has a map `g : P ⟶ Q`, `Q` finitely presented, with `Ker(f ⊗ id_T) = Ker(g ⊗ id_T)` for every `T`;
2. for each `i` there is `u : i ⟶ j` with `Ker(c.ι.app i ⊗ id_T) ⊆ Ker(F.map u ⊗ id_T)` for every `T`;
3. for each `i` there is `u : i ⟶ j` such that every `v : i ⟶ k` gives some `h` with `F.map u = F.map v ≫ h`;
4. `F.IsMittagLefflerSystem`: the members are finitely presented and every inverse system `Hom(F.obj i, T)` is Mittag-Leffler;
5. the inverse system `Hom(F.obj i, ∏ s, F.obj s)` is Mittag-Leffler, the product being the concrete `∀ s : J, F.obj s`.

For (1 ⟹ 2), mutual domination makes `c.ι.app i` factor through `g` (Tag 059D); then `Q ⟶ c.pt` factors through a stage, and two maps into a member agreeing in the colimit agree after a transition map. (2 ⟺ 3) uses 059D and that `Ker(c.ι.app i ⊗ id_T)` is the union of the `Ker(F.map v ⊗ id_T)`; (5 ⟹ 3) uses `Pi.single` and the projection. These colimit facts are proved privately by comparing `c` with `ModuleCat.directLimitCocone`.

`Module.mittagLeffler_iff_forall_finite_free`, also `Stacks.MittagLeffler.FiniteFreeTest.solution`: for `R` `v`-small and any `M : Type v`, condition 1 for maps into `M`, with `P`, `Q` and the test modules `N` in `Type v`, holds if and only if it holds for finite free `P` (`Module.Free` and `Module.Finite`). For the nontrivial direction, mutual domination for `f ∘ π`, with `π` a surjection from a finite free module, descends along `π`.

In `Stacks.MittagLeffler.PresentingSystem`, for `R` `v`-small and `M : Type v`, `freeProj : (M →₀ Shrink.{v} R) →ₗ[R] M` sends `Finsupp.single x r` to `r • x` (`freeProj_single`). An index `Idx R M` is a finite subset `T` of `M` with a finite set of candidate relations in `M →₀ Shrink.{v} R`. `freePart R M T` is the submodule supported on `T`, `rels` the span of the candidates lying in it and killed by `freeProj`, and `sys` the quotient, with transition maps `trans` (`rels_le`, `trans_mk`) and maps `toM` to `M` (`toM_mk`, `toM_trans`). The file proves `finitePresentation_freePart`; it proves neither that the members `sys` are finitely presented nor that `M` is their colimit.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059E](https://stacks.math.columbia.edu/tag/059E) | `tfae_isMittagLefflerSystem` | Domination is spelled out as containment of the kernels of the tensored maps; condition (4) is 059A's `IsMittagLefflerSystem`. |
| [05CP](https://stacks.math.columbia.edu/tag/05CP) | `Module.mittagLeffler_iff_forall_finite_free` | Mittag-Leffler is spelled out inline as condition (1) of 059E; domination as equality of the kernels of the tensored maps. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/Criteria.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
