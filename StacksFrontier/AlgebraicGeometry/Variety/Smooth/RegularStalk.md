# Regular local rings of a smooth scheme over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k and a smooth morphism `f : X → Spec k`, `AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field` proves that `𝒪_{X,x}` is a regular local ring for every point `x ∈ X`. The proof chooses an affine neighborhood supplied by the regularity theorem for a scheme smooth over k, identifies the stalk as the localization of its regular coordinate ring at the prime of x, and applies regularity of localization. No perfection or algebraic closedness of k is assumed.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 5.3 | `isRegularLocalRing_stalk_of_smooth_over_field` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Smooth/RegularStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
