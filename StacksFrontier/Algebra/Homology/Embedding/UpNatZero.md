# The zeroth index of the embedding of natural degrees

Module `StacksFrontier.Algebra.Homology.Embedding.UpNatZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ComplexShape.embeddingUpNat_f_zero` identifies the image of the natural-number index 0 under the embedding of the cochain complex shape on ℕ into that on ℤ: it is the integer 0. The equality follows by definition of the index map as the natural-number cast.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Embedding/UpNatZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
