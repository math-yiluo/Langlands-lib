# Length estimates for torsion submodules

Module `StacksFrontier.RingTheory.Length.TorsionBy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R, with lengths in `ℕ∞` and no finiteness assumption; `torsionBy R M a` is the submodule of elements killed by a.

- `Module.length_eq_add_length_quotient`: the length of M is the length of a submodule N plus that of M ⧸ N.
- `Module.length_torsionBy_mul_le`: the length of the ab-torsion is at most the length of the a-torsion plus that of the b-torsion. Multiplication by a maps the ab-torsion into the b-torsion with kernel the a-torsion; additivity and monotonicity of length give the bound.
- `Module.length_torsionBy_pow_le`: the length of the aⁿ-torsion is at most n times the length of the a-torsion, by induction on n.
- `Module.length_torsionBy_le_of_dvd_pow`: if a divides cⁿ, the length of the a-torsion is at most n times the length of the c-torsion, since the a-torsion lies in the cⁿ-torsion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Length/TorsionBy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
