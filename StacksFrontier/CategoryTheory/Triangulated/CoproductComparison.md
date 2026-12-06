# Coproduct comparison maps and distinguished triangles

Module `StacksFrontier.CategoryTheory.Triangulated.CoproductComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an existing coproduct, `sigmaComparison_naturality` shows the map \(\coprod_j R X_j\to R(\coprod_j X_j)\) is natural in the family. `preservesColimit_discreteFunctor_of_isIso_sigmaComparison` and `isIso_sigmaComparison_of_preservesColimit` characterize when the canonical map is invertible, and `preservesColimitsOfShape_discrete_of_isIso_sigmaComparison` shows that a functor whose comparison maps at all \(J\)-indexed families are invertible preserves \(J\)-indexed coproducts. `stacks_sigmaComparison_comp` factors the comparison for \(S\circ R\) as the comparison for \(S\) on \((R X_j)_j\) followed by the \(S\)-image of that for \(R\); cancellation gives invertibility for \(R\) when both the other comparisons are invertible and \(S\) reflects isomorphisms.

`stacks_coproductTriangle_distinguished` shows a family of distinguished triangles with coproducts of its vertex families has distinguished coproduct triangle. For a functor commuting with the shift, `coproductMapTriangleHom` assembles the three comparisons into a map from the coproduct of the image triangles to the image of the coproduct triangle, with connecting-map compatibility checked using the commutation with shifts. For an exact functor between pretriangulated categories, `coproductMapTriangle_mem_distTriang` shows the coproduct of the image triangles is distinguished, and `isIso_sigmaComparison_of_distTriang` deduces invertibility in the middle family from invertibility at the first and third by the triangulated five lemma `isIso₂_of_isIso₁₃` applied to that map. It requires the three coproducts and those of their images, not preservation of all coproducts by the functor. The module docstring calls `stacksCoproductTriangle`, `stacks_coproductTriangle_distinguished` and `stacks_sigmaComparison_comp` by the names `coproductTriangle`, `coproductTriangle_distinguished` and `sigmaComparison_comp`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CoproductComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 20 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Pretriangulated.coproductMapTriangle_eq`, `CategoryTheory.Pretriangulated.mapTriangle_obj_mor₃`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Limits.sigmaComparison_comp` is `CategoryTheory.Limits.stacks_sigmaComparison_comp` here; `CategoryTheory.Pretriangulated.coproductTriangle` is `CategoryTheory.Pretriangulated.stacksCoproductTriangle` here; `CategoryTheory.Pretriangulated.coproductTriangle_distinguished` is `CategoryTheory.Pretriangulated.stacks_coproductTriangle_distinguished` here.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
