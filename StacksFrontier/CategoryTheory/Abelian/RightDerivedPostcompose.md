# Right derivation and postcomposition

Module `StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor `E : B ⥤ B'` preserving homology between abelian categories, `stacksMapHomologicalComplexHomologyIso` and `mapHomotopyCategoryHomologyIso` commute `E` with the homology functors on complexes and on the homotopy category, for any complex shape; the second is lifted from the first through the quotient. For additive `F : A ⥤ B` with injective resolutions in `A`, `rightDerivedCompIso` gives a natural isomorphism `(F ⋙ E).rightDerived n ≅ F.rightDerived n ⋙ E`. `rightDerivedIsoOfNatIso` sends a natural isomorphism `F ≅ G` of additive functors to one of their right derived functors.

`rightDerivedCompIsoOfPreservesLeftHomology` works after precomposing with `P : D ⥤ A`: if `E` preserves the left homology of the degree-`n` short complex of `F` applied to the chosen injective resolution of each `P(X)`, it gives `P ⋙ F.rightDerived n ⋙ E ≅ P ⋙ (F ⋙ E).rightDerived n`, built objectwise from the short-complex homology comparison and its naturality. `mapInjectiveResolution` maps an injective resolution of `X` to one of `G(X)` under an additive functor `G` preserving homology and injective objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/RightDerivedPostcompose.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.rightDerivedCompIsoOfPreservesInjectiveObjects`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.mapHomologicalComplexHomologyIso` is `CategoryTheory.Functor.stacksMapHomologicalComplexHomologyIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
