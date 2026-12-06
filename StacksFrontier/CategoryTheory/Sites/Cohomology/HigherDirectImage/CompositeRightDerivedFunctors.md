# Comparisons for composites of right derived functors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ D` be an additive functor between abelian categories that preserves finite limits, finite colimits and injective objects. `mapInjRes` sends an injective resolution `I` of `X` to an injective resolution of `L.obj X`, with cocomplex `L` applied to `I.cocomplex` degreewise. `rightDerivedNatIso` turns a natural isomorphism `α : F ≅ G` of additive functors into isomorphisms `F.rightDerived n ≅ G.rightDerived n`.

The main result is `compRightDerivedNatIso`: if moreover `C` and `D` have injective resolutions and `G : D ⥤ E` is additive with `E` abelian, then `(L ⋙ G).rightDerived n ≅ L ⋙ G.rightDerived n`, naturally. On objects, both sides are computed from the chosen resolution of `X` and its image under `mapInjRes`; naturality follows from the naturality of `isoRightDerivedObj` along a lift of `f` to the resolutions.

The comment at the head of the file announces comparisons of cohomology under restriction to a smaller site (Tag 03YU, under the hypotheses of Tag 03A4) that are not in the file; the file holds only the general comparison above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CompositeRightDerivedFunctors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 3 are kept. The 34 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
