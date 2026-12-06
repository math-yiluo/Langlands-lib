# Tensoring isomorphisms of sheaves of modules

Module `StacksFrontier.AlgebraicGeometry.Picard.Group.TensorConstraints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For sheaves of modules over a sheaf of commutative rings on a site admitting weak sheafification of abelian presheaves, with the stated compatibility with locally bijective maps, `tensorSheafMapIso` sends isomorphisms `M ≅ M'` and `N ≅ N'` to an isomorphism between their sheaf tensor products. It is defined as `TensorPower.tensorSheafMapIso`, which tensors the two presheaf isomorphisms and then applies sheafification. The module docstring announces the invertibility of the sheafification counit, which is not in the file, and says that the file no longer carries this second name, though it does.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Picard/Group/TensorConstraints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.isIso_sheafifyAdjunction_counit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
