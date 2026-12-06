# Truncating a strictly perfect approximation

Module `StacksFrontier.Algebra.Homology.StrictlyPerfectApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `G` be a cochain complex of modules on a ringed space with no cohomology above `r`. Suppose `α : P ⟶ G` from a strictly perfect complex induces an isomorphism on cohomology above `m` and an epimorphism in degree `m`, with `m ≤ r`. If the degree-`r` cycles of `P` are a direct summand of a finite free module, then `StrictlyPerfect.exists_isStrictlyPerfect_boundedAbove_of_approximation` replaces `P` by a strictly perfect approximation with no terms above `r`.

The replacement is the canonical truncation `τ^{≤r}P`: it equals `P` up to isomorphism below `r`, is the cycles object at `r`, and is zero above `r`, so it is strictly perfect under the cycles hypothesis (`isStrictlyPerfect_truncLE`). The cohomology comparison with `G` forces `P` to have no cohomology above `r` (`isLE_of_isIso_homologyMap`). Thus the truncation inclusion is a quasi-isomorphism; composing it with `α` preserves the approximation properties.

`isDirectSummandOfFiniteFree_of_isZero` and `isDirectSummandOfFiniteFree_of_retract` show that the finite free summand condition holds for a zero module and passes to retracts, at any module universe. The degree-`r` cycles condition is a hypothesis that the file does not discharge; the module docstring's reduction of it to surjectivity on sections is not in the file. The truncation theorems use a common universe for the carrier, rings, and modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/StrictlyPerfectApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `StrictlyPerfect.epi_toCycles_of_isZero_homology`, `StrictlyPerfect.exists_isStrictlyPerfect_boundedAbove_of_approximation'`, `StrictlyPerfect.exists_section_of_surjective_sections`, `StrictlyPerfect.isDirectSummandOfFiniteFree_cycles_of_surjective_sections`, `StrictlyPerfect.retractCyclesOfSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
