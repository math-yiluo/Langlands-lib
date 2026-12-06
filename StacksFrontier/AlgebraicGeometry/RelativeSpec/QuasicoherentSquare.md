# Relative spectra of quasi-coherent algebras on affine opens

Module `StacksFrontier.AlgebraicGeometry.RelativeSpec.QuasicoherentSquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An algebra sheaf on a scheme is a sheaf of commutative rings under the structure sheaf. Its underlying module is the unit module of the algebra sheaf with scalars restricted along the structure map. For a quasi-coherent algebra sheaf, `AlgebraSheaf.isPushout_sections` and `AlgebraSheaf.isPushout_app_map` express restriction between nested affine opens as base change: the algebra of sections on the smaller open is the pushout of the larger algebra of sections and the smaller ring of base functions. The first is the affine base-change statement for the underlying quasi-coherent module, since the module structure induced by `AlgebraSheaf.algebraSections` is that of the underlying module.

`RelativeSpecSituation` bundles a scheme with a quasi-coherent algebra sheaf on it; for such a situation `isPullback_specMap_restriction` passes to spectra and identifies the smaller chart as the base change of the larger one along the open inclusion. This supplies the local squares for the relative spectrum. The module docstring also announces that these morphisms of spectra compose (Tag 01LO); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01LM](https://stacks.math.columbia.edu/tag/01LM) | `RelativeSpecSituation` |  |
| [01LN](https://stacks.math.columbia.edu/tag/01LN) | `isPullback_specMap_restriction` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.3 | `AlgebraSheaf` | special case |
| EGA | 0 5.1.3 | `IsQuasicoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpec/QuasicoherentSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RelativeSpec.specMap_restriction_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
