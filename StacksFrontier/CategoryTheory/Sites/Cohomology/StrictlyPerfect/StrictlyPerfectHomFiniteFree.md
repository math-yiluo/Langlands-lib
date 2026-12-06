# Strict perfectness in the finite-free comparison criterion

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.StrictlyPerfectHomFiniteFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The finite biproduct of r copies of the unit identifies with the recursively constructed unit power `unitPower X r` (`unitPowerIsoBiproduct`), so `IsFiniteFreeSummand` may be tested against that biproduct (`isFiniteFreeSummand_iff_retract_biproduct`). The proof decomposes a finite biproduct into the preceding finite biproduct and its last summand (`finSuccBicone`, `biproductFinSuccIso`). With weak sheafification of abelian groups and `WEqualsLocallyBijective`, `isFiniteFreeSummand_of_retract_free` transports a retraction from `SheafOfModules.free I`, I finite, into the finite-free-summand condition used by internal Hom, and `IsDirectSummandOfFiniteFree.isFiniteFreeSummand` gives the termwise condition of strict perfectness.

Consequently `strictlyPerfectHomComparison_isIso_of_isStrictlyPerfect` establishes that the ordinary-to-derived internal Hom comparison is invertible under the strict-perfectness predicate itself: the source has finite support and each term is a direct summand of a finite free module. The theorem is for module sheaves on the ringed site in the common-universe setting.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/StrictlyPerfectHomFiniteFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
