# Restricting tensor powers and their sections to an open

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.SectionTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module `M` on a scheme and an open `U`, `restrictPowSection_surjective` shows that every global section of `(M|ᵤ)⊗ⁿ` on the open subscheme comes from a section of `M^(⊗n)` over `U`. The proof transports back along the restriction–tensor-power isomorphism, then lifts from global sections of the restricted module to sections over `U`. It asserts no extension to a global section on the ambient scheme.

For an invertible `L`, `nonempty_natTensorPow_pullback_iso` gives an isomorphism between the first tensor power of the restriction of `L⊗ᵈ` and `(L|ᵤ)^(⊗d)`. It composes the first-power identification with compatibility of tensor powers and pullback.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/SectionTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
