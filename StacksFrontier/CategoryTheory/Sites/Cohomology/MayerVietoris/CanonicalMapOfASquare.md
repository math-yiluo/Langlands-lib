# K-injective resolutions and the right derived comparison

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.MayerVietoris.CanonicalMapOfASquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `exists_quasiIso_isKInjective` gives a quasi-isomorphism from any cochain complex of a Grothendieck abelian category into a K-injective complex. For an arbitrary abelian category in which every complex admits such a resolution, `isIso_unit_app_of_isKInjective` shows that, for a functor `F` on the homotopy category, a localization `L` at the quasi-isomorphisms and a right derived functor `RF` with comparison `α : F ⟶ L ⋙ RF`, the comparison `α` is invertible at every K-injective complex; it is read off Mathlib's `Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective`. The resolution of `exists_quasiIso_isKInjective` is the functorial one, `Stacks.Injectives.kInjectiveResolutionFunctor`. The module docstring also announces the existence of pointwise right derived functors, biproduct comparisons and the Mayer–Vietoris map of complexes at a ringed site, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/MayerVietoris/CanonicalMapOfASquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 2 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
