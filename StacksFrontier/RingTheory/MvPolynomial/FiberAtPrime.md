# Fibre of a polynomial localization at a prime

Module `StacksFrontier.RingTheory.MvPolynomial.FiberAtPrime`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R₀` be a commutative ring, `Q` a prime of `R₀[xᵢ]` (any index type) and `p₀ = Q ∩ R₀`. `MvPolynomial.FiberAtPrime Q` is the ring `F = R₀[xᵢ]_Q / p₀R₀[xᵢ]_Q`; it is nonzero and local. In its namespace, `mk` is the map `R₀[xᵢ] → F`, and `mk_mem_maximalIdeal_iff` says that `mk g` lies in the maximal ideal of `F` exactly when `g ∈ Q`. `residueFieldHom` is the map `κ(p₀) → F` induced by `R₀ → F`, which kills `p₀` and inverts `R₀ ∖ p₀`; `ofResidueField` extends it to `κ(p₀)[xᵢ] → F` with `xᵢ ↦ xᵢ`, and `residueMap` reduces coefficients to `κ(p₀)`. `basePrime` is the preimage of the maximal ideal of `F` under `ofResidueField`.

`FiberAtPrime.isLocalization` proves that `F` is the localization of `κ(p₀)[xᵢ]` at `basePrime`, for the algebra structure `FiberAtPrime.algebra` given by `ofResidueField`. Injectivity of `ofResidueField` (`ofResidueField_injective`) clears the denominators of a polynomial over `κ(p₀)` by a constant outside `p₀` (`exists_C_mul_eq_residueMap`), then uses that the kernel of `residueMap` is `p₀R₀[xᵢ]` and that `κ(p₀)[xᵢ]` is a domain. Every element of `F` is the class of a fraction `a/s` with `s ∉ Q`, and the reductions of `a` and `s` represent it, the reduction of `s` lying outside `basePrime`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/MvPolynomial/FiberAtPrime.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
