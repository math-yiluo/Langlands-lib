# Regularity after completing a Noetherian local base

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.RegularBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be Noetherian local and X locally of finite type over Spec A. For a point y of the base change to the completion Â lying above the closed point of Spec Â, and its image x in X, `isRegularLocalRing_stalk_pullback_completion_iff` identifies regularity of the two local rings. Their maximal-ideal completions are isomorphic by the stalk comparison, and regularity of a Noetherian local ring is equivalent to regularity of its completion.

For X proper over A, `isRegular_pullback_completion_iff` gives equivalence of regularity of the two schemes. They are locally Noetherian, so it suffices to test closed points. Properness puts closed points over the closed points of their respective bases, and the pullback supplies a point over each original closed point and the closed point of Spec Â. These are the two comparisons of Tag 0BG6. Regularity of a scheme is the library's predicate `StacksIsRegular`. The descent of regularity at an arbitrary point of the completed base change, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BG6](https://stacks.math.columbia.edu/tag/0BG6) | `isRegularLocalRing_stalk_pullback_completion_iff` | closed_fibre_equivalence |
| [0BG6](https://stacks.math.columbia.edu/tag/0BG6) | `isRegular_pullback_completion_iff` | proper_equivalence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.1.5 | `isRegularLocalRing_stalk_pullback_completion_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/RegularBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isRegularLocalRing_stalk_of_completion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
