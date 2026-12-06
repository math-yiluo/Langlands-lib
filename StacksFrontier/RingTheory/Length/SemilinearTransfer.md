# Length transfer along a surjective scalar map

Module `StacksFrontier.RingTheory.Length.SemilinearTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Module.length_eq_of_surjective_of_addEquiv`: let φ : R → T be a surjective map of commutative rings, M an R-module, N a T-module and e : N ≃+ M an additive isomorphism with e(φ(r) • n) = r • e(n). Then `Module.length R M = Module.length T N`.

With N made an R-module along φ, e is an R-linear isomorphism, so N has the same R-length as M; and since φ is surjective, the R-length of N equals its T-length (Mathlib's `Module.length_eq_of_surjective`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Length/SemilinearTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
