# Uniform bounds for derived pushforward and its truncation comparison

Module `StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.QcqsPushforwardBounds`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On an open V ⊆ Y, suppose H^q(f⁻¹V, F) vanishes for every quasi-coherent F and q ≥ N. `isLE_derivedPreimageSections_obj_of_isZero_hgroup` gives derived sections on f⁻¹V bounded above by b + N − 1 for an object E bounded above by b with quasi-coherent cohomology. The vanishing is first read as vanishing of the higher right derived functors of `Γ(f⁻¹V, -)` on quasi-coherent modules in degrees `≥ N` (`isZero_rightDerivedPlus_preimageSections_of_isZero_hgroup`), and Tag 08D4 part (3) then gives the bound.

For f : X → Y quasi-compact and quasi-separated and Y quasi-compact, uniform affine-basis vanishing yields `exists_isLE_derivedPushforward_obj`: a single N works for all such E and b, bounding Rf_*E by b + N. Applying this to the complementary lower truncation and its triangle gives `exists_isIso_homologyFunctor_map_derivedPushforward_truncGEπ`: for a uniform N, Hⁱ(Rf_*E) → Hⁱ(Rf_*τ_{≥b}E) is an isomorphism if i ≥ b + N. The truncation result applies without a boundedness assumption on E itself.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.12 | `exists_isLE_derivedPushforward_obj` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/QcqsPushforwardBounds.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
