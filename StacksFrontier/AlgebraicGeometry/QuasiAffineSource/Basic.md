# Affine morphisms are quasi-affine

Module `StacksFrontier.AlgebraicGeometry.QuasiAffineSource.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `isQuasiAffineHom_of_isAffineHom` makes an affine morphism of schemes quasi-affine, in the sense of the library's class `StacksIsQuasiAffineHom`: the inverse image of each affine open of the target is affine and hence quasi-affine, which is the defining test. The results that the module docstring announces, among them that a quasi-affine morphism into a quasi-affine scheme has quasi-affine source, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiAffineSource/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.QuasiAffineSource.basicOpen_res_pow_mul`, `Stacks.QuasiAffineSource.exists_global_basicOpen_eq`, `Stacks.QuasiAffineSource.exists_isAffineOpen_basicOpen_of_isQuasiAffine_basicOpen`, `Stacks.QuasiAffineSource.isQuasiAffine_of_forall_exists_isQuasiAffine_basicOpen`, `Stacks.QuasiAffineSource.isQuasiAffine_of_isQuasiAffineHom`, `Stacks.QuasiAffineSource.isSeparated_of_isQuasiAffineHom_of_isQuasiAffine`, `Stacks.QuasiAffineSource.quasiSeparatedSpace_of_isQuasiAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
