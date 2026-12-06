# Pullback of tensor-power sections and their ratios

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `j : Y′ → Y` and invertible L, `isInvertibleModule_schemeModulesPullback` gives invertibility of `j^*L`. `pullbackNatTensorPowIso` identifies `(j^*L)^(⊗n)` with `j^*(L^(⊗n))` for `n ≥ 0` by comparison with the integer powers. `pullSection` takes a global section across section pullback and the inverse comparison. `nonvanishingOpen_pullSection` says its nonvanishing open is the inverse image of the original: the nonvanishing locus of the pulled-back section is the preimage (Tag 0H78), and transport along the comparison isomorphism does not change it.

`map_pullbackSectionHom` gives compatibility with further restriction of the source open, and `pullbackSectionHom_top` reads the global case as the adjunction unit. `resTop_pullSection` identifies restriction of the pulled-back global section to `V′ ⊆ j⁻¹V` with pullback of its restriction to V, after the tensor-power comparison. When the denominator t is nonvanishing on V and its pullback nonvanishing on V′ ⊆ j⁻¹V, `ratioOf_pullback` shows `(j^*x)/(j^*t) = (j.appLE V V′)(x/t)` on V′. Pull back the defining product identity for the ratio, using semilinearity on sections, and use uniqueness of the ratio. The morphism `j` is arbitrary.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.13.1 | `nonvanishingOpen_pullSection` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
