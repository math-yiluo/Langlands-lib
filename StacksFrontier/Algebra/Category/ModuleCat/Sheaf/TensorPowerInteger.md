# Integer powers from right tensoring

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerInteger`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a monoidal category let E be the equivalence given by right tensoring with L. The object `pow` in degree n ∈ ℤ is Eⁿ evaluated at the unit. The natural isomorphism `powFunctorIso` identifies Eⁿ with right tensoring by that object. It is constructed upward from the unit using associators and the successor isomorphism `powSuccIso`, and downward using `cancelRightEquiv`, which lifts the components through the fully faithful right tensor functor; `powFunctorIso_succ` shows that it satisfies one successor recursion in every integer degree.

The isomorphism `mul` identifies the tensor product of powers of degrees n and m with the power of degree p, for n + m = p: the inverse of `powFunctorIso` at the power of degree n, followed by the addition law `powAddIso` of the powers of E at the unit. The theorems `mul_zero_left` and `mul_zero_right` identify multiplication by degree zero with the unitors; `mul_one_right` identifies multiplication by degree one with the successor map after identifying the first power with L. The left unit law rests on `powAppUnit_hom`, proved by induction on the degree, and `mul_succ_hom` gives the one-step recursion of `mul` in its right degree. The key compatibility `mulConj_eq` shows that `mul`, read as a comparison of right tensor functors, is the addition law for the powers of E; it is proved by induction on the right degree, with cancellation of right tensoring by L in negative degrees. The associativity identity `mul_assoc`, against the associator, then follows from the cocycle identity of that addition law. Commutativity is not treated.

For module sheaves over a commutative ring sheaf with weak sheafification of abelian groups and locally bijective weak equivalences, `tensorRightFunctor_eq` identifies strict and native right tensoring, `isEquivalence_tensorRight_iff` transfers the equivalence hypothesis between them, and `tensorPower_eq_pow` identifies the resulting powers when both functors are equivalences.

The module docstring also announces the multiplication isomorphisms and their unit, degree-one and associativity laws stated for sheaves of modules; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerInteger.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 73 declarations of the source file 64 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.MonoidalCategory.powAddIso_hom`, `Stacks.MonoidalCategory.powFunctorIsoApp_zero_hom`, `Stacks.MonoidalCategory.pow_one`, `Stacks.MonoidalCategory.pow_zero`, `Stacks.SheafOfModules.TensorPower.mulIso`, `Stacks.SheafOfModules.TensorPower.mulIso_assoc`, `Stacks.SheafOfModules.TensorPower.mulIso_one_right`, `Stacks.SheafOfModules.TensorPower.mulIso_zero_left`, `Stacks.SheafOfModules.TensorPower.mulIso_zero_right`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
