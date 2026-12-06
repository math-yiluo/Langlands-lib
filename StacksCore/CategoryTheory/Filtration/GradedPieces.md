# Graded pieces along filtration steps

Module `StacksCore.CategoryTheory.Filtration.GradedPieces`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a category `C` with zero morphisms and cokernels and an index arrow `f : i ⟶ j`, `CategoryTheory.FilteredObject.grMap f` is the functor sending a filtered object `A` to the cokernel of its transition FⁱA ⟶ FʲA. A morphism of filtered objects gives a commutative square on those transitions and hence a map on cokernels. The functor laws follow by extensionality for maps out of a cokernel. The projection is `CategoryTheory.FilteredObject.grMapπ`.

For a decreasing integer filtration, `CategoryTheory.FilteredObject.succHom p` is the arrow `op (p+1) ⟶ op p`, and `CategoryTheory.FilteredObject.gr p` is the resulting graded-piece functor `A ↦ FᵖA/Fᵖ⁺¹A`. These definitions do not require an abelian category. The module docstring also describes the functor Fil(𝒜) ⥤ Gr(𝒜) to graded objects, the quotients X/FⁱX, the short exact rows 0 → FⁱA → FʲA → gr_f(A) → 0 and additivity of gr_f; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0120](https://stacks.math.columbia.edu/tag/0120) | `gr` | the graded pieces `gr^p(A) = F^pA/F^{p+1}A` of the text before 05SP, as functors |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/CategoryTheory/Filtration/GradedPieces.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 70 declarations of the source file 6 are kept. The 64 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
