# Flatness on ringed spaces

Module `StacksFrontier.AlgebraicGeometry.RingedSpace.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of ringed spaces. `AlgebraicGeometry.IsFlatAt f x` is flatness of 𝒪_{Y,f(x)} → 𝒪_{X,x}; `IsFlat f` means this holds at every x ∈ X.

For a sheaf F of 𝒪_X-modules, `IsFlatOverAt f F x` means Fₓ is flat as a module over 𝒪_{Y,f(x)}, using restriction of scalars along that same stalk map. `IsFlatOver f F` quantifies this at all source points. Relative flatness concerns this restricted scalar action rather than flatness of Fₓ over 𝒪_{X,x} alone.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02N3](https://stacks.math.columbia.edu/tag/02N3) | `IsFlatAt` | flat at a point |
| [02N3](https://stacks.math.columbia.edu/tag/02N3) | `IsFlat` | flat |
| [08KT](https://stacks.math.columbia.edu/tag/08KT) | `IsFlatOverAt` | part (1) |
| [08KT](https://stacks.math.columbia.edu/tag/08KT) | `IsFlatOver` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 6.7.1 | `IsFlatAt` | f flat at x |
| EGA | 0 6.7.1 | `IsFlat` | f flat |
| EGA | 0 6.7.1 | `IsFlatOverAt` | F f-flat at x |
| EGA | 0 6.7.1 | `IsFlatOver` | F f-flat (all x) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RingedSpace/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
