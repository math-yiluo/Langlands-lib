# Flat cokernels from termwise tensor exactness

Module `StacksFrontier.Homology.TorAmplitude.Termwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, `tensorComplex` tensors a cochain complex `K` termwise on the right with `M` (terms `K^n ⊗ M`, differentials `d^n ⊗ id`, by `tensorComplex_X` and `tensorComplex_d`). `IsComplexOfFlats` means all the terms of `K` are flat; `HasTorAmplitudeIn` requires `Hⁱ(K ⊗_R M) = 0` outside `[a, b]` for every module `M`, using this termwise tensor. Under both conditions, `cokernel_flat_of_termwise_torAmplitude` makes `coker(d^{a−1})` flat; `K` need not be bounded.

Only the universal vanishing in degree `a − 1` is used: `rTensor_range_subtype_injective_of_exact` deduces that `im d^{a−1} ↪ K^a` remains injective after tensoring. Then `flat_quotient_of_rTensor_subtype_injective` makes its quotient in the flat module `K^a` flat (a four-lemma argument; Tag 00M5). The test is ordinary termwise tensoring, not the derived Tor amplitude of Tag 0652.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/Termwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
