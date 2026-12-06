# Integral closure of an affine blowup chart

Module `StacksFrontier.RingTheory.Blowup.IntegrallyClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and I an ideal. `Ideal.IsIntegrallyClosed I` says that every element of R integral over I (`RingHom.IsIntegralElemOverIdeal` along the identity) lies in I. `Ideal.isIntegralElemOverIdeal_id_iff` describes integrality of x over I as a monic relation xᵏ + ∑_{j<k} c_j xʲ = 0 of positive degree k with c_j in I^(k−j).

## Main results

- `RingHom.IsIntegralElemOverIdeal.exists_pow_mem`: an element integral over I has a positive power in I. Hence radical ideals are integrally closed (`Ideal.isIntegrallyClosed_of_isRadical`), and so are prime ideals (`Ideal.IsPrime.isIntegrallyClosed`).
- `Ideal.isIntegrallyClosed_map_of_inverse`: integral closedness of I passes to I.map f when f : R → S has a two-sided inverse ring map g.
- `Ideal.isIntegrallyClosed_span_singleton` and `Ideal.isIntegrallyClosed_pow_span_singleton`: over an integrally closed domain A, every principal ideal (t) and every power of it is integrally closed. For t ≠ 0, dividing the relation by tᵏ gives a monic relation over A for x/t in the fraction field.
- `exists_algebraMap_eq_of_isIntegral_affineBlowup` and `isIntegrallyClosed_affineBlowup`: let A be an integrally closed domain, a in I nonzero, and suppose every power Iⁿ is an integrally closed ideal. Then an element of a fraction field K of A integral over `affineBlowup I a` = A[I/a] lies in it, and A[I/a] is an integrally closed ring.

For the last result, `exists_pow_mul_eq_of_forall_mem_affineBlowup` writes the coefficients of a monic relation for z over A[I/a] as d_j/aᴺ with d_j in Iᴺ, and `pow_mul_add_sum_eq_zero_of_monic_relation` turns it into a monic relation for u = aᴺz over A whose coefficient in degree j lies in (Iᴺ)^(m+1−j). So u lies in A, then in Iᴺ, and z = u/aᴺ lies in A[I/a]. Since N depends on z, all powers of I are assumed integrally closed.

## Watch for

The module docstring also announces that elements of I are integral over I, the case of the maximal ideal of a local ring, and a test of integral closedness of Iⁿ on one chart; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Blowup/IntegrallyClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 20 are kept. The 10 left out are not needed by the results for which the extract is made: `Ideal.isIntegralElemOverIdeal_id_of_mem`, `Ideal.isIntegral_affineBlowup_of_mem_pow`, `Ideal.isIntegrallyClosed_maximalIdeal`, `Ideal.isIntegrallyClosed_pow_of_isIntegral_affineBlowup`, `Ideal.isIntegrallyClosed_top`, `Ideal.mem_pow_span_singleton_of_isIntegral_affineBlowup`, `RingHom.IsIntegralElemOverIdeal.isIntegral_affineBlowup`, `add_sum_mul_pow_eq`, `affineBlowup_span_singleton_self`, `mul_pow_eq_zero_of_monic_relation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
