# Spreading out a regular element with flat quotient

Module `StacksFrontier.AlgebraicGeometry.RegularImmersion.SpreadingOut`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B be a flat, finitely presented commutative A-algebra, q a prime of B, and p its contraction. If h acts injectively on B_q/pB_q, `isSMulRegular_and_flat_quotient_atPrime` proves that h is regular in B_q and B_q/(h) is flat over A, by the local flatness criterion for the flat local map A_p → B_q (whose fibre is identified by `map_maximalIdeal_eq_map_of_isLocalization`). When h lies in q, `exists_notMem_isSMulRegular_and_flat_quotient_away` gives a basic neighbourhood D(g) of q where h remains regular and B_g/(h) is A-flat. The proof first spreads quotient flatness to a principal open, then shrinks again so every element killed by h is killed by some power of the new denominator, with the exponent allowed to depend on the element; this uses that the kernel of multiplication by h on B_g is finitely generated (`fg_ker_lsmul_of_flat_quotient`).

Independently, `exists_notMem_forall_flat_quotient_away_of_fg` spreads flatness of quotients of B_q by finitely many finitely generated ideals contained in q to one common principal neighbourhood. Finite presentation supplies openness of the flat loci for these quotients (`exists_notMem_forall_flat_atPrime_quotient_of_fg`), and `flat_quotient_away_of_forall_of_fg` passes from flatness at the primes of D(g) to flatness of the localization; no flatness of B over A is assumed for this separate statement.

The module docstring also announces flatness of B_g/(h) alone, a version of the spreading out assuming a finitely generated kernel of multiplication by h, and stability of relative effective Cartier divisors under base change; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RegularImmersion/SpreadingOut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 16 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.SpreadingOut.exists_notMem_flat_quotient_away`, `Stacks.RingTheory.SpreadingOut.exists_notMem_isSMulRegular_and_flat_quotient_away_of_fg_ker`, `Stacks.RingTheory.SpreadingOut.exists_notMem_smul_ker`, `Stacks.RingTheory.SpreadingOut.injective_lTensor_mulLeft_of_flat_quotient`, `Stacks.RingTheory.SpreadingOut.isSMulRegular_tmul_of_flat_quotient`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
