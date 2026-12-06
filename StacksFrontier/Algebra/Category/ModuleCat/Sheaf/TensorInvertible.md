# The tensor product of invertible sheaves of modules is invertible

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorInvertible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of rings is a sheaf. A sheaf `L` of `O`-modules is called invertible when tensoring on the left by `L` is an equivalence of the category of sheaves of `O`-modules. The file proves that the tensor product of two invertible sheaves of modules is invertible. All names below are in the namespace `Stacks.SheafOfModules`.

## Main definitions

- `TensorLeftUniversal O hO L F`: for a given endofunctor `F` of sheaves of modules, natural maps `L.val ⊗ M.val ⟶ F(M)` from the objectwise presheaf tensor product through which every map to a sheaf factors uniquely. It describes `M ↦ L ⊗ M` without assuming sheafification exists.
- `IsInvertible O hO L` (class): some functor with this universal property is an equivalence.
- `tensorLeftSheafifyFunctorMap`, `tensorLeftFunctorMap`: a morphism of the left factor (presheaf or sheaf) induces a natural transformation of the tensor functors; no invertibility is assumed.

## Main results

- `TensorLeftUniversal.uniqueIso`: two functors with the universal property are canonically isomorphic.
- `tensorLeftFunctorUniversal` and `isInvertible_iff_tensorLeftFunctor_isEquivalence`: the library's sheafified tensor functor `sheafTensor.obj L` has the universal property, so `L` is invertible iff that functor is an equivalence (the `IsEquivalence` instance `tensorLeftFunctor_isEquivalence` follows).
- `tensorLeftSheafifyFunctorIsoSheafify`: sheafifying the left factor first does not change the sheafified tensor functor.
- `tensorLeftSheafifyFunctorTensorIso`, `tensorLeftFunctorObjIso`: tensoring by `L ⊗ N` is isomorphic to tensoring by `N` and then by `L`.
- `tensorProduct_isInvertible` (instance): if `L` and `N` are invertible, so is `L ⊗ N`.

## Proofs

The chain `(L ⊗ N) ⊗ - ≅ sheafify((L.val ⊗ N.val) ⊗ -) ≅ L ⊗ (N ⊗ -)` erases an early sheafification on each side, using that sheafification inverts the relevant morphisms after tensoring (Tag 05NA, from imported files), and uses the presheaf associator in the middle; a functor isomorphic to a composite of equivalences is an equivalence.

## Watch for

- `IsInvertible` is the library's own class, in the form "tensoring is an equivalence" (Tag 0FFM (1)), not the "two-sided inverse" form (Tag 0FFN).
- Only part (1) of Tags 01CT and 040A is proved.
- The sheafification results need `WEqualsLocallyBijective` and `HasWeakSheafify` for abelian groups; `IsInvertible` itself needs neither.
- Rings and modules share one universe `w`, independent of the site universes.

## References

Tag 01CS and Tag 0409 (the definition), Tag 01CT and Tag 040A, part (1) (the main theorem); Tags 05NA, 0FFM and 0FFN are also named.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CS](https://stacks.math.columbia.edu/tag/01CS) | `IsInvertible` | invertible |
| [0409](https://stacks.math.columbia.edu/tag/0409) | `IsInvertible` | invertible |
| [01CT](https://stacks.math.columbia.edu/tag/01CT) | `tensorProduct_isInvertible` | tensor_invertible |
| [040A](https://stacks.math.columbia.edu/tag/040A) | `tensorProduct_isInvertible` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorInvertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 22 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.tensorLeftFunctorMap_comp`, `Stacks.SheafOfModules.tensorLeftFunctorMap_id`, `Stacks.SheafOfModules.tensorLeftSheafifyFunctorMap_comp`, `Stacks.SheafOfModules.tensorLeftSheafifyFunctorMap_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
