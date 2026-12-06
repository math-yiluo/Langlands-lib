# A closed immersion as a limit of closed immersions of finite presentation

Module `StacksFrontier.AlgebraicGeometry.Descent.Finiteness.ClosedImmersionLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file proves that a closed immersion `f : X ⟶ Y` into a quasi-compact, quasi-separated scheme is the limit of a directed inverse system of closed subschemes of Y whose closed immersions into Y are of finite presentation.

## Main results

- `isLimit_of_iSup_ker_eq`: let `D` be a cofiltered diagram of schemes over Y, with structure morphisms `t j : D j ⟶ Y` (natural in j) that are monomorphisms, and let `p` be a cone from X with `p j ≫ t j = f` for every j, where f is a closed immersion. If the supremum of the ideal sheaves `(t j).ker` is `f.ker`, the cone is a limit cone. Helper lemmas give its lift (`coneLift_of_iSup_ker_eq`) and the lift's characterizing properties.
- `exists_isLimit_closedImmersion_finitePresentation`: for f a closed immersion and Y quasi-compact and quasi-separated, there are a nonempty directed preorder I in the universe of the schemes, a diagram `D : Iᵒᵖ ⥤ Scheme`, closed immersions of finite presentation `t i : D i ⟶ Y`, and a limit cone from X whose legs composed with `t i` give f.

## Proof

The index set consists of the ideal sheaf data below `f.ker` whose closed immersion is of finite presentation, ordered by inclusion; it is directed because the sum of two such ideals is again one, and its supremum is `f.ker` by the library's `Stacks.Flatness.le_iSup_finitePresentationSubscheme` (Tag 01PG for ideal sheaf data). For the limit property, a cone over a cofiltered diagram induces a single morphism to Y, which kills every ideal of the system, hence `f.ker`, and so factors uniquely through f.

## Watch for

The system and its pieces (`kerFinitePresentationDiagram` and related definitions) are private; of the system, only the existence statement is public. Ideal sheaves are Mathlib's `Y.IdealSheafData`.

## References

Tag 01PG, Tag 01TV.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09ZP](https://stacks.math.columbia.edu/tag/09ZP) | `exists_isLimit_closedImmersion_finitePresentation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/Finiteness/ClosedImmersionLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
