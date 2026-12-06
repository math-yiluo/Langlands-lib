# Coherence and symmetry for tensor Euler calculations

Module `StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Symmetry`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A curve over a field is locally of finite type and hence locally Noetherian. Accordingly, `isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve` makes a finite locally free module of constant rank coherent, and `isCoherent_tensorSheaf_of_isCurve` gives coherence of its tensor product with a coherent module. The file also registers `SheafOfModules.isFiniteLocallyFreeOfRank_unit`, the structure sheaf as finite locally free of rank one, as an instance.

For any scheme proper over the field, `eulerCharacteristic_tensorSheaf_comm` proves that swapping the two coherent factors does not change the Euler characteristic. The tensor symmetry isomorphism identifies the resulting sheaves, so their Euler characteristics agree. This result does not require either factor to be locally free or the scheme to be a curve. The module docstring also announces `deg(𝒪_X) = 0` and the tensor Euler formula at `E = 𝒪_X`; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Symmetry.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.curveDegree_unit_eq_zero`, `AlgebraicGeometry.eulerCharacteristic_unit_tensor_eq_curveDegree_add`, `AlgebraicGeometry.exists_eulerCharacteristic_unit_tensor_eq_curveDegree_add`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
