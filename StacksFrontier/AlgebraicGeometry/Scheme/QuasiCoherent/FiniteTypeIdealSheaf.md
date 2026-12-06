# Finite type of ideal sheaves and inverse images

Module `StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.FiniteTypeIdealSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Finite type for `Scheme.IdealSheafData` means the ideal is finitely generated on each affine open. The file gives a local criterion and proves stability under inverse image.

`isFiniteType_of_forall_exists_basicOpen` assumes `H`, which gives each point of each affine open a basic neighborhood with finitely generated ideal. The defining sections of those neighborhoods generate the unit ideal. The ideal sheaf restriction is extension of the ideal to the localized section ring, so `Ideal.fg_of_localizationSpan` proves finite generation on the entire affine open.

`IsFiniteType.comap` says that the inverse image of a finite type ideal sheaf along any scheme morphism is of finite type. The proof chooses basic opens of the source mapping into affine opens of the target. There the inverse image is the extension of a finitely generated ideal along the ring map.

References are Stacks Project, Tag 01QX and Tag 01TV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/FiniteTypeIdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
