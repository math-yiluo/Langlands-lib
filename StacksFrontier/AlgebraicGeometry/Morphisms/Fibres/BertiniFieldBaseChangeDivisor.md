# Specialized divisors under field extension

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChangeDivisor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K/k` and `F/k` be extensions with compatible embeddings into a common extension M. For the original linear system over k, `baseChangeComparison` compares the two-step base change `X_K ×_{Spec K} Spec M` with `X_F`; `isPullback_baseChangeComparison` identifies it with the base change along `Spec M → Spec F`. This is pasting of the squares through K and cancellation of the square through F.

If a coefficient tuple a over F maps to a′ over M after matching the original and extended basis indices, `specializedDivisor_baseChangeFamily_eq_comap` identifies the ideal sheaf of the zero scheme of the base-changed system's specialized section for a′ with the pullback of the ideal sheaf for a. The isomorphism `pullbackCompModuleIso` sends the iterated pullbacks of the basis sections to their direct pullbacks, so the two linear combinations agree. The lemma `exists_isPullback_specializedDivisor_baseChangeFamily` gives the resulting Cartesian square of zero schemes over F and M.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFieldBaseChangeDivisor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
