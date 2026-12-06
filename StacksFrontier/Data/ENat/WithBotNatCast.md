# Natural number casts in extended naturals with bottom

Module `StacksFrontier.Data.ENat.WithBotNatCast`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A natural number cast into `WithBot ℕ∞` is never top (`natCast_ne_top_withBot`), by injectivity of the inclusion of ℕ∞ and finiteness of the original cast. Conversely, if d is neither bottom nor top, `eq_natCast_unbotD_toNat` recovers it as the cast of `(d.unbotD 0).toNat`. Remove the bottom wrapper, then use that a finite extended natural number is recovered from its natural-number value.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Data/ENat/WithBotNatCast.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
