# Presentations of a tensor product of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPresentations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules over a sheaf of commutative rings `𝒪` on a site `(C, J)`, the file shows that presentations of two sheaves give a presentation of their tensor product: from exact sequences `F₂ → F₁ → F → 0` and `G₂ → G₁ → G → 0` one gets an exact sequence `(F₂ ⊗ G₁) ⊞ (F₁ ⊗ G₂) → F₁ ⊗ G₁ → F ⊗ G → 0`. The declarations are in the namespace `Stacks.SheafOfModules.TensorPresentations`.

## Main results

- `exact_tensorSheaf_presentations_on_site`: if `F₂ → F₁ → F` and `G₂ → G₁ → G` are exact and `F₁ → F`, `G₁ → G` are epimorphisms, then the complex `(F₂ ⊗ G₁) ⊞ (F₁ ⊗ G₂) → F₁ ⊗ G₁ → F ⊗ G` is exact, its first map being `f₂ ⊗ 1` on the first summand and `1 ⊗ g₂` on the second. Hypotheses: `J.WEqualsLocallyBijective`, `HasWeakSheafify` and `HasSheafify` for abelian groups in the module universe.
- `tensorSheafMapOnSite_epi`: the tensor product of two epimorphisms is an epimorphism.
- `tensorSheafSwap`: on a ringed space, the isomorphism `F ⊗ G ≅ G ⊗ F` induced by the presheaf swap.

## Proof

Tensoring with a fixed sheaf of modules on the left preserves colimits, by the library's result that the tensor product commutes with colimits; the right-hand version follows through the braiding. Hence both are additive and right exact. A private lemma valid in any abelian category then combines the two right exact sequences: from exact `A → B → E` and `Z → E → T` with epimorphisms `B → E`, `D → Z`, `E → T` and a commuting square through `D → B`, the sequence `A ⊞ D → B → T` is exact.

## Watch for

- Exactness is that of `ComposableArrows.mk₂`, exactness at the middle term; epimorphy onto `F ⊗ G` is the separate epimorphism lemma.
- On a site, the ring sheaf and the modules share one universe `w`. The ringed-space swap needs `X : RingedSpace.{u, u}`.
- The tensor product is the library's own bifunctor `Stacks.SheafOfModules.Tensor.sheafTensor`, not a Mathlib monoidal structure on sheaves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPresentations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 11 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorPresentations.exact_tensorSheaf_presentations`, `Stacks.SheafOfModules.TensorPresentations.tensorSheafMap_epi_of_epi_of_epi`, `Stacks.SheafOfModules.TensorPresentations.tensorSheafSwapOnSite_naturality`, `Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap_naturality`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
