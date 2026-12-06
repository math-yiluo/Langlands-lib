# The structure-sheaf case of the tensor Euler formula

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme proper over a field, `eulerCharacteristic_tensor_unit` shows that tensoring a coherent module `E` with the structure sheaf does not change its Euler characteristic, by the unit isomorphism `E ⊗ 𝒪_X ≅ E`. Coherence of `E` and of `𝒪_X` is taken as instance arguments.

If the scheme has dimension at most one and `E` is finite locally free of rank `n`, `eulerCharacteristic_tensor_unit_eq_curveDegree_add` rewrites this value as `1·deg(E) + n·χ(𝒪_X)`, using the formula for `deg(E)` as a difference of Euler characteristics. It supplies the structure-sheaf case of [Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV), not the formula for a general coherent second factor. The existential version announced in the module docstring, which also supplies coherence of the tensor product, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_eulerCharacteristic_tensor_unit_eq_curveDegree_add`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
