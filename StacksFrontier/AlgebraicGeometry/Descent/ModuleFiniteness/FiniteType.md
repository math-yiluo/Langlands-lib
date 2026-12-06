# Finite type is invariant under a module isomorphism

Module `StacksFrontier.AlgebraicGeometry.Descent.ModuleFiniteness.FiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For modules M, N on a scheme and an isomorphism e : M ≅ N, `isFiniteType_of_iso` takes an explicit proof that M is of finite type to a proof for N. It applies the invariance theorem for sheaves of modules. The module docstring announces descent of finite type along fpqc coverings, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/ModuleFiniteness/FiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isFiniteType_of_pullback_fpqc`, `AlgebraicGeometry.isFiniteType_of_pullback_of_flat_surjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
