# Projective and locally projective morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S`, `StacksIsProjective f` means that there is a closed immersion from `X` into the projective bundle `𝐏(E) = Projₛ(Sym E)` of a finite type quasi-coherent module on `S`, whose composite with the projection is `f`. The bundle is the relative Proj constructed by `Stacks.SymGraded.schemeProjectiveBundle`. The definition takes quasi-coherence of the graded pieces as a witness; `isProjective_of_isClosedImmersion` supplies it from quasi-coherence of `E`.

The projection of such a bundle is projective (`isProjective_schemeProjectiveBundleToBase`), using the identity immersion. Every projective morphism is separated (`StacksIsProjective.isSeparated`), since both a closed immersion and the bundle projection are separated.

`IsLocallyProjective` asks for an open cover of `S` on each member of which the restriction is projective. These are conditions (1) and (3) of Stacks Project Tag 01W8. H-projectivity, condition (2), uses a closed immersion into a projective space over the base and is a different predicate.

The module docstring also announces a morphism over the affine line that is not projective; that example is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01W8](https://stacks.math.columbia.edu/tag/01W8) | `StacksIsProjective` | projective |
| [01W8](https://stacks.math.columbia.edu/tag/01W8) | `IsLocallyProjective` | locally projective |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.2 | `StacksIsProjective` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Projective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_not_isProjective`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective` is `AlgebraicGeometry.StacksIsProjective` here; `AlgebraicGeometry.IsProjective.isSeparated` is `AlgebraicGeometry.StacksIsProjective.isSeparated` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
