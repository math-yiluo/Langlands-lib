# Absolute derived functors from resolutions

Module `StacksFrontier.CategoryTheory.Functor.Derived.Absolute`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any functor `L : C ⥤ D`, a right extension of `F` along `L` that is a pointwise right Kan extension at `L.obj P` has invertible comparison at `P` if `L` maps every Hom set out of `P` bijectively (`RightExtension.isIso_hom_app_of_bijective`). The dual `LeftExtension.isIso_hom_app_of_bijective` concerns a left Kan extension and Hom sets into an object `I`. The identity at such an object supplies the initial or terminal object of the index category for the pointwise Kan extension.

Now let `L` be a localization for `W`. If every object `X` admits `s : P ⟶ X` in `W` with `L` bijective on Hom sets out of `P`, every functor `F` out of `C` has a pointwise left derived functor (`hasPointwiseLeftDerivedFunctor_of_resolutions`). The dual coresolution hypothesis gives pointwise right derived functors (`hasPointwiseRightDerivedFunctor_of_coresolutions`). Under the same hypotheses a natural transformation between functors on `D` is invertible once it is invertible at every such `L.obj P` (`isIso_of_isIso_app_of_resolutions`, dually `isIso_of_isIso_app_of_coresolutions`), since every object of `D` is isomorphic to one.

`isLeftDerivedFunctor_comp_of_resolutions` and `isRightDerivedFunctor_comp_of_coresolutions`: under the corresponding hypothesis these derived functors are absolute. If `LF` is a left derived functor of `F` with comparison `α`, then for every `G` the composite `LF ⋙ G` is a left derived functor of `F ⋙ G` with the whiskered comparison, and dually. The proof compares `LF ⋙ G` with the total derived functor of `F ⋙ G` by `leftDerivedLift`; both comparison maps are invertible at the resolving objects, so the comparison is invertible by the previous criterion.

The module docstring calls the right-hand existence result `hasPointwiseRightDerivedFunctor_of_resolutions`; its name in the file is `hasPointwiseRightDerivedFunctor_of_coresolutions`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 I 5.7 | `RightExtension.isIso_hom_app_of_bijective` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Absolute.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
