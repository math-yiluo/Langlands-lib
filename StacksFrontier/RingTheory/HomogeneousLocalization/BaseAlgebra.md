# Scalars on homogeneous localization

Module `StacksFrontier.RingTheory.HomogeneousLocalization.BaseAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative R-algebra graded by an additive commutative monoid with decidable equality, with pieces R-submodules, and let U be a submonoid of A. `HomogeneousLocalization.instAlgebra` equips the homogeneous localization with the R-algebra structure whose scalar action is on numerators. Its structure map is `R → A₀ → A_(U)` by `algebraMap_eq_fromZeroRingHom_comp`; `stacks_val_fromZeroRingHom` reads the second arrow as `a ↦ a/1`.

The inclusion into the ordinary localization is injective, so the scalar multiplication identity follows from the ordinary one, and `stacks_val_algebraMap` verifies compatibility of structure maps under this inclusion. See [Stacks 01NO](https://stacks.math.columbia.edu/tag/01NO).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/HomogeneousLocalization/BaseAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `HomogeneousLocalization.isScalarTower_localization`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `HomogeneousLocalization.val_algebraMap` is `HomogeneousLocalization.stacks_val_algebraMap` here; `HomogeneousLocalization.val_fromZeroRingHom` is `HomogeneousLocalization.stacks_val_fromZeroRingHom` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
