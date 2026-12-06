# The mapping cone of a DG module homomorphism

Module `StacksFrontier.Algebra.DGA.Cone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism f : K ⟶ L of right differential graded modules over a differential graded algebra, `DifferentialGradedModule.cone` constructs the mapping cone with its linear coordinates in L × K; its module is `coneObject f`, with underlying module L × K. The degree-n piece is Lⁿ × Kⁿ⁺¹. The differential `coneD` sends (l, k) to (dₗl + f(k), −dₖk). The right action is coordinatewise.

`coneGradingDecomposition` combines the direct sum decompositions of L and K[1]. The differential squares to zero because the differentials of L and K do and f commutes with them. Its two coordinates satisfy the Leibniz rule by the rules for L and K[1] and the right linearity of f.

`coneIncl` is the homomorphism l ↦ (l, 0) from L; `coneProj` is (l, k) ↦ k into K[1]. The structure `Cone f` specifies a cone up to a linear equivalence with L × K: the grading, the differential, and these two maps with their coordinate formulas; `cone f` inhabits it with the identity coordinates. `coneModule`, `coneInclusion` and `coneProjection` are the module and the two maps of `cone f`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KA](https://stacks.math.columbia.edu/tag/09KA) | `cone` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/Cone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
