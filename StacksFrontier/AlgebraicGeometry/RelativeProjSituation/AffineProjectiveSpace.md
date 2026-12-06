# The polynomial presentation of the top Proj chart

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.AffineProjectiveSpace`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the graded algebra is generated in degree one at the top open, a given finite family spans its degree-one sections, and the degree-zero map from the base section ring is surjective, then `surjective_topPolyHom` proves that the associated graded map from a polynomial ring over the base section ring is surjective. The degree-one entries are lifted from the finite family, with an extra zero coordinate; together with the coefficients they generate the target.

The irrelevant-ideal containment for the map supplies the everywhere-defined morphism `topProjHom`. It is a closed immersion (`isClosedImmersion_topProjHom`, by Tag 01N0), and for every integer n the pullback of the degree-n twist is isomorphic to the degree-n twist of the source (`nonempty_pullback_topProjHom_twistingSheaf`). `topProjHom_comp_projToSpecCoeff` computes the map to the spectrum of the base section ring by its degree-zero coefficient map. These are results on the absolute top chart.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.5 | `topProjHom_comp_projToSpecCoeff` | ψ = identity of Γ(S |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/AffineProjectiveSpace.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
