# Effaceable δ-functors are universal

Module `StacksCore.CategoryTheory.Abelian.DeltaFunctor.Effaceable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main definitions and results

Let `A` be abelian and `B` preadditive. For a cohomological δ-functor `F` from `A` to `B`, a `DeltaFunctor.Effacement` of `X` in degree `n + 1` is a monomorphism `ι : X ⟶ I` such that `Fⁿ⁺¹(ι) = 0`. `DeltaFunctor.Effaceable` asks for such a monomorphism for every object and every positive degree.

If `F` is effaceable and `B` is balanced, `DeltaFunctor.isUniversal_of_effaceable` extends each natural transformation `F⁰ ⟶ G⁰` uniquely to a morphism of δ-functors. For an effacement, the connecting map `Fⁿ(I/X) ⟶ Fⁿ⁺¹(X)` is epic and, in a balanced target, a cokernel of `Fⁿ(I) ⟶ Fⁿ(I/X)`. A degree-`n` transformation lifts by descending its component on `I/X` composed with the target connecting map along this cokernel. A biproduct compares effacements and gives independence and naturality of the lift; pushing out along the first map of an arbitrary short exact sequence proves compatibility with its connecting map. Recursion constructs the extension, and cancellation of the epic connecting maps proves uniqueness.

`DeltaFunctor.Effaceable.of_isZero_injective` supplies effaceability if `A` has enough injectives and every `Fⁿ` with `n > 0` vanishes on injectives: embed into an injective object. Under the same hypotheses and a balanced target, `DeltaFunctor.isUniversal_of_isZero_injective` gives universality.

`DeltaFunctor.IsUniversal.isoOfIso` extends an isomorphism `F⁰ ≅ G⁰` between the degree-zero parts of two universal δ-functors. The extensions of the isomorphism and its inverse are inverse by degree-zero uniqueness.

## Watch for

Neither the definition of effaceability nor the uniqueness of an extension requires a balanced target. The cokernel argument used to construct the extension does.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [010T](https://stacks.math.columbia.edu/tag/010T) | `isUniversal_of_effaceable` | an effaceable δ-functor is universal (Grothendieck's Tohoku argument) |
| [010T](https://stacks.math.columbia.edu/tag/010T) | `isUniversal_of_isZero_injective` | enough injectives and `Fⁿ(I) = 0` for `I` injective, `n > 0`: universal |
| [010U](https://stacks.math.columbia.edu/tag/010U) | `isoOfIso` | universal δ-functors with the same `F⁰` are isomorphic, extending `F⁰ ≅ G⁰` |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Abelian/DeltaFunctor/Effaceable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 60 declarations of the source file 54 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.DeltaFunctor.Effaceable.liftFamily_zero`, `CategoryTheory.DeltaFunctor.Effacement.lift_unique`, `CategoryTheory.DeltaFunctor.IsUniversal.isoOfIso_hom_app_zero`, `CategoryTheory.DeltaFunctor.IsUniversal.isoOfIso_inv_app_zero`, `CategoryTheory.DeltaFunctor.IsUniversal.iso_ext`, `CategoryTheory.DeltaFunctor.isUniversal_of_forall_exists_mono`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
