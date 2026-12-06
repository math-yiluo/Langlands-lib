# Precomposition of left derived functors

Module `StacksFrontier.CategoryTheory.Functor.Derived.PrecompQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `q : C' ⥤ C` be a functor such that precomposition by `q` is fully faithful on natural transformations into `H`. `isRightKanExtension_precomp_whiskering`: if `α : L ⋙ LF ⟶ F` makes `LF` a right Kan extension of `F` along `L`, then `LF` with the whiskered counit is a right Kan extension of `q ⋙ F` along `q ⋙ L`. The relevant extension categories are equivalent, so the terminal extension object is preserved. `isLeftDerivedFunctor_precomp_whiskering`: consequently, if `L` is a localization at `W` and `LF` a left derived functor of `F` along it, then `LF` is a left derived functor along `q ⋙ L` for any class `W'` of maps of `C'` which `q ⋙ L` localizes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/PrecompQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
