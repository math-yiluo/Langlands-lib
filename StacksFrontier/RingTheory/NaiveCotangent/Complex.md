# Surjectivity of the canonical polynomial presentation

Module `StacksFrontier.RingTheory.NaiveCotangent.Complex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.CommAlg.NaiveCotangentComplex.canonical_presentation_surjective` states that for an algebra `S` over a commutative ring `R`, evaluation `MvPolynomial.aeval id : MvPolynomial S R → S`, from the polynomial algebra with a variable for each element of `S`, is surjective. Each element is the image of its indexed variable. This supplies presentation data, not a comparison of cotangent complexes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/NaiveCotangent/Complex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
