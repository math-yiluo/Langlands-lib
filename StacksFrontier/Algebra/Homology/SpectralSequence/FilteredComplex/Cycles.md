# Cycles and boundaries of a filtered cochain complex

Module `StacksFrontier.Algebra.Homology.SpectralSequence.FilteredComplex.Cycles`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex `K` in an abelian category and subobjects `Fᵖ Kⁿ`, the subobject calculus uses the following terms of `Kⁿ`:
- `cycles`: `Z_r(p, n) = Fᵖ Kⁿ ⊓ (dⁿ)⁻¹(F^(p+r) Kⁿ⁺¹)`;
- `boundaries`: `D_r(p, n) = Z_(r-1)(p+1, n) ⊔ dⁿ⁻¹(Z_(r-1)(p-r+1, n-1))`.

Under `dⁿ` each family maps to the same family with indices `(p+r, n+1)` (`exists_cycles_le`, `exists_boundaries_le`). This uses the image–preimage adjunction plus `d² = 0`, and does not require monotonicity of `F`.

Assume now that `F` decreases in `p`. Write `W = D_r ⊓ Z_r` at `(p, n)` and `V = dⁿ⁻¹(Z_r(p-r, n-1))`. The key identities for the page quotient `Z_r / W` are:

- `kernelNumerator_eq`: the intersection of `Z_r` with the differential preimage of the target denominator, `kernelNumerator`, equals `Z_(r+1) ⊔ W`.
- `boundaries_succ_inf_eq`: `Z_(r+1) ⊓ (W ⊔ V) = Z_(r+1) ⊓ D_(r+1)`.
- The incoming image `V` already lies in `Z_(r+1)` (`exists_cycles_le_cycles_succ`). Adjoining it to `Z_(r+1) ⊔ W` does not change the numerator (`cycles_succ_sup_eq_kernelNumerator`).

In the proofs of the harder inclusions, a map into a join is decomposed after precomposing by an epimorphism. For the kernel identity one subtracts a suitable lift of the boundary part of its differential, leaving a map into the next cycle subobject. The general subobject tools in `CategoryTheory.Subobject` include recovery of such lifts through images (`exists_factors_iff`), the monomorphism induced by enlarging the numerator of a quotient with a fixed denominator (`quotientMap`), and the epimorphism induced by enlarging the denominator at a fixed numerator (`enlargeDen`).

Reference: Stacks Project, Homological Algebra, Section 12.24.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Cycles.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
