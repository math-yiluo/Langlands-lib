# A polynomial criterion for quasi-regular sequences

Module `StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Algebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring, `f : Fin c → R` and `J = (f₀, …, f_{c-1})`. `isQuasiRegular_ofFn_iff`: the sequence `List.ofFn f` is quasi-regular exactly when the map `associatedGradedMap f : (R/J)[T₀, …, T_{c-1}] → ⨁_d J^d/J^{d+1}`, sending `Tᵢ` to the degree-one class of `fᵢ`, is bijective. The proof identifies the polynomial algebra with the tensor-product source of the module-theoretic canonical map (`tmulQuotOne`, inserting the class of `1`).

`IsQuasiRegularRel f` is a coefficient test: every polynomial `p` over `R` whose degree-`d` evaluations `∑_{|e| = d} f^e · coeff e p` all lie in `J^{d+1}` has all its coefficients in `J`. Since that map is always surjective, the test is equivalent to its bijectivity (`isQuasiRegularRel_iff_bijective`). The test transports along ring isomorphisms (`isQuasiRegularRel_ringEquiv`) and passes to any localization of `R` (`IsQuasiRegularRel.localization`, by flat base change of quasi-regularity). Towards the converse, `exists_mul_coeff_mem_of_localization` clears denominators in the coefficient condition at one localization, and `mem_of_forall_maximal` shows that `a ∈ I` when at every maximal ideal `m` some `t ∉ m` has `t * a ∈ I`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/Algebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.RegularIdealSheaf.tmulQuotOne_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
