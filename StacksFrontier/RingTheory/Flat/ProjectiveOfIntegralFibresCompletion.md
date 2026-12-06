# The completed case of projectivity with geometrically integral fibres

Module `StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresCompletion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian ring, `C` a flat finite type `A`-algebra with Spec C → Spec A geometrically integral, and `I` a nonzero ideal of `A`. Assume that `D ⊗[A] C` is projective over `D` for every quotient ring `D` of `A` by a nonzero ideal. `Module.Projective.tensorProduct_adicCompletion` then shows that `Â ⊗[A] C` is projective over the `I`-adic completion `Â` of `A`, by the projectivity criterion over the complete Noetherian ring `Â` with the ideal `IÂ`.

`AdicCompletion.surjective_algebraMap_quotient_map` shows that `A → Â/IÂ` is surjective when `I` is finitely generated, and `AdicCompletion.le_ker_algebraMap_quotient_map` that its kernel contains `I`, so the hypothesis applies to `D = Â/IÂ`. The associated-prime condition of the criterion follows from geometric integrality, since `IÂ` lies in the Jacobson radical of `Â`. `AdicCompletion.smul_top_ne_top_of_le` shows that `𝔪Â ≠ Â` for every proper ideal `𝔪` of `A` containing `I`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibresCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
