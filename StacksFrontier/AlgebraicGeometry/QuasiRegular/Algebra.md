# The polynomial map to an associated graded ring

Module `StacksFrontier.AlgebraicGeometry.QuasiRegular.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `f : Fin c → R` and `J = (f₀, …, f_{c-1})`. `associatedGradedMap` is the `R/J`-linear map `(R/J)[T₀, …, T_{c-1}] → ⨁_d J^d/J^{d+1}`; by `associatedGradedMap_monomial` it sends the monomial `a T^e`, with `a ∈ R` read modulo `J`, to the class of `f^e a` in degree `|e|` (`associatedGradedMap_X` for a variable). By `associatedGradedMap_mul` it is a map of `(R/J)[T]`-modules, packaged as `associatedGradedLin`, and `associatedGradedIdeal` is its kernel, an ideal of `(R/J)[T]`.

The map is the module-valued quasi-regularity map `quasiRegularCanonicalMap` for the module `R`, with the class `quotOne` of `1` inserted in the second factor of its tensor-product source. Every element of that source has the form `q ⊗ quotOne` (`exists_tmul_quotOne`), since that factor is cyclic. Surjectivity of the canonical map therefore gives `associatedGradedMap_surjective` and the additive equivalence `gradedQuotEquiv : (R/J)[T] ⧸ associatedGradedIdeal ≃+ ⨁_d J^d/J^{d+1}`.

For a polynomial `p` over `R` and a finite set `S` of exponents containing its support, `gradedPartOn f p S d` is `∑_{e ∈ S, |e| = d} f^e · coeff e p`. `associatedGradedMap_map_eq_zero_iff`: the reduction of `p` modulo `J` maps to zero exactly when `gradedPartOn f p S d ∈ J^{d+1}` for every `d`. The proof writes the image as a sum of classes `gradedClass` in distinct degrees and projects to each degree. No quasi-regularity hypothesis is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiRegular/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 30 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.QuasiRegular.gradedPartOn_mem`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
