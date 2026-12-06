# From an annihilator prime to a radical-annihilator prime

Module `StacksFrontier.RingTheory.AssociatedPrime.Spellings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The colon ideal obtained from the span of a single module element agrees with the colon ideal computed at that single element (`colon_span_singleton_eq_colon_singleton`). The theorem `isAssociatedPrime_of_isAssociatedPrimeStacks` then shows, with no hypothesis on the ring, that a Stacks associated prime (`IsAssociatedPrimeStacks`, a prime equal to the annihilator of an element) is associated in Mathlib's radical-annihilator convention (`IsAssociatedPrime`): a prime annihilator is already radical. The module docstring also announces the identification of the associated primes of R/I with `Submodule.associatedPrimes I` and the agreement of several sets of associated primes; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AssociatedPrime/Spellings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.AssociatedPrimeStacks.assPrimes_eq_assStacks`, `Stacks.RingTheory.AssociatedPrimeStacks.assStacks_eq_associatedPrimes`, `Stacks.RingTheory.AssociatedPrimeStacks.assStacks_subset_associatedPrimes`, `Stacks.RingTheory.AssociatedPrimeStacks.associatedPrimes_quotient_eq_submodule_associatedPrimes`, `Stacks.RingTheory.AssociatedPrimeStacks.colon_bot_quotient_eq_colon`, `Stacks.RingTheory.AssociatedPrimeStacks.colon_span_singleton_eq_annihilator`, `Stacks.RingTheory.AssociatedPrimeStacks.colon_span_singleton_eq_torsionOf`, `Stacks.RingTheory.AssociatedPrimeStacks.mem_assAssociatedPrimes_iff_isAssociatedPrimeStacks`, `Stacks.RingTheory.AssociatedPrimeStacks.mem_ass_iff_isAssociatedPrimeStacks`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
