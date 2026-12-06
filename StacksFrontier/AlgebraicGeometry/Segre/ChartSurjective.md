# Surjectivity on Segre charts and Chow's lemma

Module `StacksFrontier.AlgebraicGeometry.Segre.ChartSurjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a Segre chart indexed by a pair (i,j), the ratios of Segre coordinates with the second index fixed at j are the pullbacks of the first factor's coordinate ratios, and fixing the first at i gives the second factor's ratios (`divBySection_segreSection_fst`, `divBySection_segreSection_snd`, from the general `Stacks.SheafOfModules.divBySection_modulePullbackSection_of_le`). These generate the rings on the coordinate charts, and their pullbacks together generate the fiber-product chart ring. Thus the chart ring maps are surjective (`surjective_chartHom_segreSections`) and the integral Segre morphism is a monomorphism (`mono_segreMorphism`), into projective space of dimension nm + n + m (`hasSegreMonoZSharp`, `hasSegreMonoZ`).

The file uses this monomorphism to prove the dense Chow modification property (`hasDenseChowModification`) and its weaker ordinary form (`hasChowModification`) for a separated, quasi-compact, locally finite type morphism over a Noetherian base. The module docstring also announces that the Segre morphism is a closed immersion and that the Segre embedding exists over every base; those statements are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0200](https://stacks.math.columbia.edu/tag/0200) | `hasDenseChowModification` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 7.0.6 | `hasDenseChowModification` | Noetherian base |
| SGA | 4 XII 7.1 | `hasDenseChowModification` | Noetherian case |
| EGA | II 5.6.1 | `hasDenseChowModification` | (a); (i),(ii) |
| SGA | 4½ Arcata 3.4.3 | `hasDenseChowModification` | Chow's lemma step |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/ChartSurjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 13 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Segre.hasSegreEmbedding`, `AlgebraicGeometry.Segre.hasSegreEmbeddingSharp`, `AlgebraicGeometry.Segre.hasSegreEmbeddingZSharp`, `AlgebraicGeometry.Segre.isClosedImmersion_segreMorphism`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
