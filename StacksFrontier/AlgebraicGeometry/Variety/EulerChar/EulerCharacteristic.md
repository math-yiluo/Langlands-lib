# Euler characteristic of a coherent sheaf

Module `StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The Euler characteristic of a coherent sheaf on a proper scheme over a field is the alternating sum of the dimensions of its cohomology over that field.

`AlgebraicGeometry.eulerCharacteristic` takes a proper structure morphism f : X ⟶ Spec k and a sheaf F with `F.IsCoherent`. It returns an integer using `finsum` over n : ℕ, with the nth term given by the finrank of `cohomologyOverField k f F n` times (−1)ⁿ. `eulerCharacteristic_eq_finsum` states this defining equality by reflexivity.

The definition does not itself use properness or coherence: `finsum` is 0 when infinitely many terms are nonzero, and `Module.finrank` is 0 on an infinite-dimensional space, so the value is the intended one only where the cohomology is finite-dimensional and vanishes in large degrees.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BEJ](https://stacks.math.columbia.edu/tag/0BEJ) | `eulerCharacteristic` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.5.1 | `eulerCharacteristic` | field base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/EulerChar/EulerCharacteristic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
