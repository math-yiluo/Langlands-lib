# Separatedness from relative ampleness

Module `StacksFrontier.AlgebraicGeometry.RelativelyAmple.Separated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → S` be a morphism of schemes and L an invertible `𝒪_X`-module with `Stacks.RelativeAmple.IsRelativelyAmple f L`. Then `AlgebraicGeometry.Scheme.Modules.IsRelativelyAmple.isSeparated` proves that f is separated. Separatedness can be tested over affine opens `V ⊆ S`. On `f⁻¹(V)` the restricted L is ample, so `f⁻¹(V)` is separated as a scheme. Its map to the terminal scheme factors through `f⁻¹(V) → V`, and since V is affine, hence separated, separatedness of that composite implies separatedness of `f⁻¹(V) → V`. The theorem takes the relatively ample invertible module explicitly.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VI](https://stacks.math.columbia.edu/tag/01VI) | `IsRelativelyAmple.isSeparated` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 4.6.3 | `IsRelativelyAmple.isSeparated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativelyAmple/Separated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
