# Shifting the second factor of the total tensor

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.TotalComplexShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes A and Z and an integer k, `tensorTotalShiftIso₂` identifies Tot(A⊗Z[k]) with Tot(A⊗Z)[k]. It transports the second-variable shift isomorphism of a totalized bifunctor, Mathlib's `CochainComplex.mapBifunctorShift₂Iso`, through passage to underlying presheaf complexes (`mapBifunctorUnderlyingShiftIso`, together giving `underlyingTensorShiftIso₂`) and additive sheafification (the instance `sheafificationAdditive`, from the sheafification adjunction). On the underlying bidegree summand whose first degree is t the comparison carries the sign (−1)^(tk) (`ι_underlyingTensorShiftIso₂_hom_f`). `tensorTotalSection_eq_unit_ι` records that a local pure tensor is the sheafification unit applied to a summand inclusion. This is a complex-level comparison for the second slot, not a two-variable coherence theorem for derived tensor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
