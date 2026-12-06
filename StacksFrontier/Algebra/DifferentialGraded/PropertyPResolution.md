# Construction of a property-(P) resolution

Module `StacksFrontier.Algebra.DifferentialGraded.PropertyPResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a lawful differential graded algebra over a commutative ring and M a lawful right DG A-module. `Stacks.DifferentialGraded.DGModule.exists_propertyP_resolution` gives a lawful right DG module P carrying a `PropertyPFiltration` and a map P → M satisfying `IsQuasiIsomorphism`: in each degree it lifts cocycles modulo boundaries and reflects when a cocycle maps to a boundary. For algebra and module carrier universes v and w, the constructed carrier is in `max v w`.

Each cover Pᵢ surjects onto its target degreewise and on homogeneous cocycles, and is an admissible extension of two direct sums of shifts of the regular module. Iterating covers of the kernels gives an augmented chain ⋯ → P₁ → P₀ → M. Its direct-sum total module P = ⨁_{i ≥ 0} Pᵢ[i] uses the internal differential with sign (−1)ⁱ in column i, together with the transition to column i − 1. The augmentation takes the zeroth component. It lifts cocycles there; exactness of the chain and lifting of cocycles into each cover show that a total cocycle mapping to a boundary is itself a boundary, by induction on a finite support interval.

The filtration introduces each shifted column in two steps, first the submodule of its free extension and then the whole column. The horizontal differential lands in an earlier column, and the graded retractions of the free extensions split the successive inclusions on the underlying graded modules. The bottom stage and successive quotients are consequently direct sums of shifts of A.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KP](https://stacks.math.columbia.edu/tag/09KP) | `exists_propertyP_resolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/PropertyPResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 106 declarations of the source file 104 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DifferentialGraded.DGModule.homogeneous_preimage_of_surjective`, `Stacks.DifferentialGraded.DGModule.resolutionMap_exact_cocycles`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
