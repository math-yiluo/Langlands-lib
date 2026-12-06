# Factoring a map through canonical upper truncation

Module `StacksFrontier.Algebra.Homology.SpectralSequence.FilteredComplex.CanonicalTruncation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a map of integer cochain complexes in an abelian category and suppose X is strictly zero above n. The map `liftTruncLE` from X to τ≤ⁿY applies truncation to f after inverting τ≤ⁿX → X. The inclusion for X is invertible by strict boundedness, and naturality of the inclusion proves `liftTruncLE_ιTruncLE`: the composite into Y is f. Strict boundedness is a condition on the terms of X.

The module docstring still describes the canonical truncation filtration, its graded pieces and their derived-category description; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/CanonicalTruncation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 2 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
