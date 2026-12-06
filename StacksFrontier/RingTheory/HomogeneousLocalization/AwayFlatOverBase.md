# Graded pieces over a ring mapping into degree zero

Module `StacksFrontier.RingTheory.HomogeneousLocalization.AwayFlatOverBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative R-algebra with an additive grading `(A_i)`, indexed by an additive commutative monoid with decidable equality, such that the image of R lies in `A₀`. `GradedRing.toSubmodules` makes each `A_i` an R-submodule of A with the same underlying set: scalar multiplication is multiplication by a degree-zero element. `GradedRing.toGradeZero` corestricts the algebra map to `R → A₀`, with underlying value the original algebra map by `coe_toGradeZero_apply`. This requires only containment of the scalar image in `A₀`, not equality with `A₀`.

The module docstring announces a flatness theorem for `HomogeneousLocalization.Away 𝒜 a` over `R`; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/HomogeneousLocalization/AwayFlatOverBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 3 are kept. The 10 left out are not needed by the results for which the extract is made: `GradedRing.instGradedRingToSubmodules`, `GradedRing.mem_toSubmodules`, `GradedRing.ofSubmodulesHom`, `GradedRing.ofSubmodulesHom_apply`, `GradedRing.toSubmodulesHom`, `GradedRing.toSubmodulesHom_apply`, `HomogeneousLocalization.Away.flat_fromZeroRingHom_comp`, `HomogeneousLocalization.Away.toSubmodulesEquiv`, `HomogeneousLocalization.Away.toSubmodulesEquiv_fromZeroRingHom_comp`, `HomogeneousLocalization.Away.val_toSubmodulesEquiv`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
