# Pointwise base change of the unramified locus

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.BaseChangeLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a cartesian square with `f′ : X′ → Y′` the base change of `f : X → Y`, suppose f is locally of finite type. For `x′ ∈ X′` and its image `x ∈ X`, `unramifiedAt_iff_of_isPullback` gives f′ unramified at x′ if and only if f is unramified at x. No flatness or finite-presentation hypothesis is imposed on the base-change morphism.

For locally finite-type maps, pointwise unramifiedness is equivalent to formal unramifiedness of the stalk map: an affine unramified chart gives the stalk condition by localization, and the converse shrinks an affine neighbourhood to a basic open using the finite-type criterion. The pullback square is then restricted to affine opens forming a pushout of section rings; the pointwise algebraic pushout result applies at the corresponding primes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0475](https://stacks.math.columbia.edu/tag/0475) | `unramifiedAt_iff_of_isPullback` | base change of the unramified locus |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 I 3.5 | `unramifiedAt_iff_of_isPullback` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/BaseChangeLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
