# H-projectivity, properness and local projectivity

Module `StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An H-projective morphism is H-quasi-projective (`IsProjectiveMorphism.isHQuasiProjective`) since its closed immersion into projective space is a quasi-compact immersion. It is also projective in the bundle sense (`IsProjectiveMorphism.isProjective`): identify projective `n`-space over `S` with the projectivization of the free module of rank `n + 1` over `S`.

`isProjectiveMorphism_iff_isHQuasiProjective_and_isProper` characterizes H-projectivity as H-quasi-projectivity plus properness, without a quasi-compactness or quasi-separatedness assumption on the base. In the converse direction properness of the composite and separatedness of projective space over the base give properness of the immersion. Its image is then closed, so it is a closed immersion.

`projectiveSpaceOverCongr` identifies projective spaces over isomorphic bases by their presentations as pullbacks of the integral model; `projectiveSpaceOverCongr_hom_over` identifies the resulting structure maps. `IsProjectiveMorphism.of_iso` uses this comparison to transport a closed immersion across isomorphisms of both source and target.

`isLocallyProjective_of_isLocallyProjectiveMorphism` takes a cover on which the base changes are H-projective and proves local projectivity in the bundle sense. The images of the covering maps are opens of the base, and over each one the restriction is isomorphic as a morphism to the corresponding base change. It proves this direction of Tag 01WB.

The module docstring also announces a factorisation of an H-quasi-projective morphism as an open immersion followed by an H-projective morphism; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01W9](https://stacks.math.columbia.edu/tag/01W9) | `IsProjectiveMorphism.isHQuasiProjective` | H-quasi-projective |
| [01W9](https://stacks.math.columbia.edu/tag/01W9) | `IsProjectiveMorphism.isProjective` | projective |
| [0BCL](https://stacks.math.columbia.edu/tag/0BCL) | `isProjectiveMorphism_iff_isHQuasiProjective_and_isProper` | (2) |
| [01WB](https://stacks.math.columbia.edu/tag/01WB) | `isLocallyProjective_of_isLocallyProjectiveMorphism` | the implication from a local H-projective cover |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.3 | `isProjectiveMorphism_iff_isHQuasiProjective_and_isProper` | (i)+(ii) in H-form |
| EGA | II 7.3.9 | `isProjectiveMorphism_iff_isHQuasiProjective_and_isProper` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjective/HProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isOpenImmersion_isProjectiveMorphism_of_isHQuasiProjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
