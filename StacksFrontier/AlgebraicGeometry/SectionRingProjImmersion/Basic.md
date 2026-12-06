# Dense open immersion into the Proj of an ample section ring

Module `StacksFrontier.AlgebraicGeometry.SectionRingProjImmersion.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ample invertible module L on X, let `r : X → Proj Γ_*(X,L)` be the canonical map to the Proj of its section ring. `ι_comp_projHomOfIsAmple` identifies r on a positive-degree nonvanishing open `X_a` with its chart map, via the identification of X with the union of the nonvanishing opens.

If L is ample and `X_a` is affine, `isOpenImmersion_chartHom` factors the chart morphism as the isomorphism `X_a ≅ Spec Γ(X, X_a)`, `Spec` of the degree-zero chart ring map (bijective for ample L, hence an isomorphism) and the standard open immersion `Proj.awayι`. Ample L supplies such a chart around each source point, identified with the inverse image of the corresponding target open, so `isOpenImmersion_projHomOfIsAmple` follows by target locality. `denseRange_projHomOfIsAmple` also gives dense image because X is quasi-compact and the nonvanishing opens cover it. The result is a dense open immersion, not a general isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01Q1](https://stacks.math.columbia.edu/tag/01Q1) | `isOpenImmersion_projHomOfIsAmple` | open immersion |
| [01Q1](https://stacks.math.columbia.edu/tag/01Q1) | `denseRange_projHomOfIsAmple` | dense image |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.5.2 | `isOpenImmersion_projHomOfIsAmple` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingProjImmersion/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
