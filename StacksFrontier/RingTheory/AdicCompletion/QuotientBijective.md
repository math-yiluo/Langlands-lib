# Reduction modulo the completion ideal

Module `StacksFrontier.RingTheory.AdicCompletion.QuotientBijective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal I of R, the completion map induces a bijection R/I→R̂/IR̂. The quotient of R̂ by IR̂ is identified with R/I by evaluating at level one, since that evaluation is surjective and its kernel is the extended ideal. The theorem `quotientMap_bijective` checks that this identification inverts the map induced by completion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/QuotientBijective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
