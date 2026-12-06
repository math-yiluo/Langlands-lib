# Finite type of a quasi-coherent module is local

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeSubmodule.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent 𝒪_X-module M, `isFiniteType_of_restrict_cover` proves finite type when every restriction M|_{U_i} to a member of an open cover is of finite type. Refine by affine opens contained in cover members, use preservation of finite type under restriction, and identify the quasi-coherent restriction on each affine with the sheaf associated to a finite module of sections. The cover criterion for finite type concludes. The supplied cover itself need not be affine or finite. The transport of finite type and of isomorphisms along open immersions, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.instIsOpenImmersionLiftOpensRange`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isCompact_preimage_ι`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_restrict_of_opensRange_le`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_restrict_restrict_of_le`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isFiniteType_restrict_sup`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.isIso_restrictFunctor_map_of_opensRange_le`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.liftOpensRange`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.liftOpensRange_ι`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.quasiCompact_ι`, `Stacks.AlgebraicGeometry.FiniteTypeSubmodule.restrictFunctorIsoOfOpensRange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
