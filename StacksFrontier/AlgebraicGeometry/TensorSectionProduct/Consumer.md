# Nonvanishing of a tensor extension on the original open

Module `StacksFrontier.AlgebraicGeometry.TensorSectionProduct.Consumer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be quasi-compact and quasi-separated, L invertible with `HasPointwiseNonvanishing`, and F invertible and quasi-coherent. For a global section s of `L^(⊗n)` with `n ≥ 1` and `t ∈ F(X_s)`, `Stacks.TensorSectionProduct.exists_tensorPow_tensorSection_nonvanishingLocus` gives `p ∈ ℕ` divisible by n, a global section `σ` of `L^(⊗p)` with `X_σ = X_s`, and a global section `τ` of `F ⊗ L^(⊗p)` whose nonvanishing on `X_s` agrees with that of t.

The section-extension theorem supplies `τ|_{X_s} = t ⊗ σ|_{X_s}`; the tensor product nonvanishing criterion applies because both factors are invertible and `σ` is nonvanishing there. The conclusion compares loci only on `X_s`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorSectionProduct/Consumer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
