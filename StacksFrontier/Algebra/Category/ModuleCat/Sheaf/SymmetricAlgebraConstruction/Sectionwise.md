# The sectionwise graded symmetric algebra

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.Sectionwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a category and `F` a presheaf of `O`-modules. The file assembles the presheaves `U ↦ Symⁿ_{O(U)}(F(U))` into a `ℤ`-graded algebra of presheaves of modules, in the library's sense `Stacks.GradedAlgebra`, with zero pieces in negative degrees. No sheaf condition is involved.

## Main definitions

- `SymPow.symmetricPowerInt n R M`: the submodule `Symⁿ_R(M)` of the symmetric algebra `Sym_R(M)` for `n ≥ 0`, the zero submodule for `n < 0`. Degree zero is the unit submodule (`symmetricPowerInt_zero_eq_one`), degree one the image of the generator (`symmetricPowerInt_one_eq_range`), and `symmetricPowerInt_mul_le` shows that degree `i` times degree `j` lies in degree `i + j`; `symMapIntₛₗ` is the base change along a ring map and a semilinear map.
- `PresheafOfModules.symPowInt n F`: the presheaf with sections `symmetricPowerInt n (O(U)) (F(U))`, restriction maps induced by those of `F`; `symPowIntVal` reads a section as an element of `Sym_{O(U)}(F(U))`.
- `symPowIntMul`, `symPowIntOne`: multiplication and unit, those of `Sym_{O(U)}(F(U))`.
- `symPowIntGradedAlgebra`: the graded algebra on `n ↦ symPowInt n F`.
- `symPowIntGen`: the degree-one generator `F ⟶ symPowInt 1 F`, `m ↦ ι m`.

## Main results

- `symPowIntMul_comm`: homogeneous multiplication is commutative in every pair of degrees, as a heterogeneous equality between degrees `i + j` and `j + i`; `symPowIntGradedAlgebra_genCommutes` is the degree-one case for the generator.
- `symPowInt_eq_zero_of_neg`: sections in negative degree vanish.

## Proofs

All pieces are submodules of one ring `Sym_R(M)`, so the algebra laws are `mul_assoc`, `one_mul`, `mul_one` there, transported by `symPowInt_heq_of_degree_eq`, which turns an equality of degrees and of underlying elements into a heterogeneous equality.

## Watch for

- `symPowInt (n : ℤ) F` has the same sections as the `ℕ`-indexed `symPow n F` of another file but is not the same term; the file does not identify them.
- Both `F` and `symPowInt n F` have module universe `max w a`, with `w` the ring universe.
- The module docstring also announces a sectionwise identification of degree zero with `O`; it is not in this file.

## References

Section 17.21 (Tag 01CF), Tag 0FQW, Tag 01CG.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/Sectionwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 30 are kept. The 9 left out are not needed by the results for which the extract is made: `PresheafOfModules.symPowIntGradedAlgebra_one`, `PresheafOfModules.symPowIntRestrict_coe`, `PresheafOfModules.symPowIntVal_map`, `PresheafOfModules.symPowIntVal_zeroEquiv`, `PresheafOfModules.symPowIntZeroEquiv`, `PresheafOfModules.symPowIntZeroEquiv_naturality`, `PresheafOfModules.symPowIntZeroEquiv_one`, `SymPow.symMapIntₛₗ_coe`, `SymPow.symmetricPowerInt_natCast`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
