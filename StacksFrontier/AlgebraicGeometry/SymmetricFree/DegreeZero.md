# Degree zero of the symmetric algebra of a module sheaf

Module `StacksFrontier.AlgebraicGeometry.SymmetricFree.DegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R, the degree-zero part of `Sym_R(M)` consists of scalars. `algebraMap_mem_symmetricPowerInt_zero` gives one inclusion, and `algebraMap_algebraMapInv_of_mem_symmetricPowerInt_zero` recovers the degree-zero element from its scalar. For a semilinear map over `R → S`, `algebraMapInv_mapₛₗ_of_mem_symmetricPowerInt_zero` identifies the map on this part with the ring map.

For a presheaf of modules `F` over a presheaf of commutative rings `O`, the sectionwise equivalences `symmetricAlgebraPieceZeroEquiv` between degree zero of the sectionwise symmetric algebra and the ring of scalars assemble naturally into `symmetricAlgebraPieceZeroIso` with the structure presheaf. Under the stated weak sheafification and local-bijectivity hypotheses, and the sheaf condition for the underlying ring presheaf, `sheafifiedSymmetricPieceZeroIso` sheafifies this comparison to the structure module. With abelian-group sheafification, `sheafifiedSymmetricPieceZeroPresentation` transports the global presentation of the structure sheaf to degree zero for any `F`, without a presentation hypothesis on `F`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricFree/DegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
