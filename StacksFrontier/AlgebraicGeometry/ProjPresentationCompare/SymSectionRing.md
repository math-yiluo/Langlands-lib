# Comparing the graded section rings of the sheaf symmetric algebra

Module `StacksFrontier.AlgebraicGeometry.ProjPresentationCompare.SymSectionRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `E` with quasi-coherent symmetric algebra pieces and any open `U`, the sheaf graded algebra and relative Proj situation presentations of `Sym(E)` have graded section rings with the same homogeneous summands. The maps `situationSectionRingHom` and `situationSectionRingHomInv` are the identity on each summand; the homogeneous product and unit identities make them ring maps. The identities `situationSectionRingHomInv_hom` and `situationSectionRingHom_inv` show they are inverse by direct sum induction.

The graded map `situationGradedHom` commutes with restriction (`situationGradedHom_res`) and respects the structure map from the functions on `U` (`situationSectionRingHom_strHom`). The inverse preserves each degree by `situationSectionRingHomInv_mem`. The comparison is by maps of the two ring structures, not an assertion that those structures are definitionally equal.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPresentationCompare/SymSectionRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
