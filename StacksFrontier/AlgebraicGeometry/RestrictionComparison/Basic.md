# Comparing successive base changes for finite presentation

Module `StacksFrontier.AlgebraicGeometry.RestrictionComparison.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`FinitePresentationOver T` is the full subcategory of `Over T` on the morphisms of finite presentation. Pullback preserves finite presentation and therefore gives a base-change functor `finitePresentationBaseChange g` on these subcategories. For a commutative square `q ≫ u = v ≫ p` of schemes, `finitePresentationPullbackSquareIso` identifies the two successive base-change functors by the canonical pullback isomorphism; by `finitePresentationPullbackSquareIso_hom_app_hom`, its component in `Over V` is the usual comparison of the two iterated pullbacks (`Over.pullbackSquareObjIso`). The module docstring describes the restrictions to the complement of finitely many closed points and to the punctured local schemes, and their comparison (Tag 0E8Q); these constructions are not in the file, which proves the comparison for an arbitrary commutative square.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RestrictionComparison/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 4 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
