# Algebraic spaces over a scheme

Module `StacksFrontier.AlgebraicGeometry.Spaces.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An algebraic space over S in a chosen big fppf site, `AlgebraicGeometry.IsAlgebraicSpace`, is a presheaf of sets on the slice site which is an fppf sheaf (field `isSheaf`), has representable diagonal (`diagonal_representable`), and admits a surjective étale atlas from a representable presheaf (`exists_atlas`). Representability is relative to the Yoneda embedding of the slice; the atlas conditions test surjectivity and étaleness after every representable base change. The instance `etale_isStableUnderComposition` records stability of étale morphisms of schemes under composition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [025Y](https://stacks.math.columbia.edu/tag/025Y) | `IsAlgebraicSpace` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 I 4.6 | `etale_isStableUnderComposition` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.etale_respectsIso`, `AlgebraicGeometry.isSheaf_prod_self`, `AlgebraicGeometry.isZariskiLocalAtTarget_isAffineHom`, `AlgebraicGeometry.subfunctor_eqToHom_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
