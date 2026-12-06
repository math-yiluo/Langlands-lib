# Generic points under an open immersion

Module `StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion j : U → X of schemes, a point u is the generic point of an irreducible component of U exactly when j(u) is the generic point of an irreducible component of X. `AlgebraicGeometry.mem_genericPoints_of_isOpenImmersion_apply` gives the backward direction: the closure of u is the preimage of the closure of j(u), and the preimage of an irreducible component meeting the open range is an irreducible component. `AlgebraicGeometry.genericPoints_map_of_openImmersion` gives the forward direction, since an open immersion is generalizing.

The module docstring describes a criterion for a separated morphism that is an open immersion on the members of an open cover of its source to be an open immersion; that criterion is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/FindingAffineOpens/OpenImmersionCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_genericPoint_specializes`, `AlgebraicGeometry.injective_of_openCover_source_of_separated_of_genericPoints_injOn`, `AlgebraicGeometry.isOpenImmersion_of_openCover_source_of_separated_of_genericPoints_injOn`, `AlgebraicGeometry.mem_range_diagonal_of_diagonal_mem_range`, `AlgebraicGeometry.mem_range_diagonal_of_mem_genericPoints`, `AlgebraicGeometry.pullback_fst_diagonal_apply`, `AlgebraicGeometry.pullback_fst_eq_snd_of_mem_genericPoints`, `AlgebraicGeometry.pullback_snd_diagonal_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
