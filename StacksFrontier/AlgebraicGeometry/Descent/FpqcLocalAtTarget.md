# An affine criterion for fpqc locality on the target

Module `StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsStableUnderFlatBaseChange` records stability of a morphism property under flat base change. Stability under all base changes gives this property (`isStableUnderFlatBaseChange_of_isStableUnderBaseChange`), but the criterion here only requires the flat version. `pullback_snd_comp_iff` identifies the base change along k of a base change along g with the base change along the composite.

`isLocalAtTarget_fpqcPrecoverage_of_affineDescent` (Tag 02KP, fpqc case) proves fpqc locality on the target if a property is Zariski local on the target, stable under flat base change, and descends along surjective flat morphisms of affine schemes. After reducing to an affine target, refine the fpqc covering, which is quasi-compact, by finitely many flat morphisms from affine schemes that are jointly surjective. Their disjoint union gives a single surjective flat morphism of affine schemes to which the descent hypothesis applies. `iff_of_fpqcZeroHypercover_of_affineDescent` gives the relative criterion when descent is only known for morphisms in a class stable under base change. `isLocalAtTarget_fpqcPrecoverage` uses a descent instance for all surjective flat quasi-compact morphisms.

The instance `isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` proves the descent step of Tag 02L6. Universal injectivity and universal closedness descend, giving a closed embedding on underlying spaces and reducing to the affine ring calculation. There, surjectivity of the map on sections descends by faithful flatness. The applications listed in the module docstring (quasi-compactness, surjectivity, finite type, closed immersions and open diagonals being fpqc local on the base) are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KP](https://stacks.math.columbia.edu/tag/02KP) | `isLocalAtTarget_fpqcPrecoverage_of_affineDescent` | the fpqc case |
| [02L6](https://stacks.math.columbia.edu/tag/02L6) | `isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` | the descent step |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 IV 6.4.1 | `iff_of_fpqcZeroHypercover_of_affineDescent` | Case C = ⊤ |
| EGA | IV 2.7.1 | `isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` | (xii) |
| SGA | 1 VIII 5.5 | `isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` | closed-immersion clause |
| SGA | 3 IV 4.7 | `isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` | partial |
| SGA | 4 IV 8.5.5 | `isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/FpqcLocalAtTarget.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 16 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
