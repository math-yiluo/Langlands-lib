# Trivial self-braiding for an invertible module

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerConstraints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring sheaf on a site with weak sheafification of abelian groups and locally bijective weak equivalences, `tensorSheafBraiding_self_eq_refl` proves that interchanging the two factors of `M ⊗ M` is the identity for an invertible module M. The braiding acts by a compatible scalar section (`exists_braiding_smul`) and fixes the images of `a ⊗ a`. A locally surjective pairing supplies, on a covering sieve, finitely many pairs `x_i, y_i` whose paired values sum to 1 (`exists_dualBasis_cover`). After passing to a common refinement (`exists_sieve_forall`), the difference of the scalar from 1 annihilates each tensor `x_i ⊗ x_i`. Evaluating against the two copies of `y_i` (`eq_zero_of_dualBasis_smul_tmul_self`, `eq_one_of_dualBasis_smul_tmul_self`) and using `eq_zero_of_mul_sq_eq_zero` forces the scalar to be 1 there, and separatedness gives equality everywhere. The scalar lemma uses that the squares of finitely many elements summing to 1 generate the unit ideal.

The right unit isomorphism `tensorLeftFunctorObjUnitIso` sheafifies the presheaf right unitor and applies the counit of sheafification. By `tensorLeftFunctorObjUnitIso_hom_app`, it sends the image of s ⊗ r to r • s; the lemmas `sheafify_map_toSheafify_app` and `counit_toSheafify_app` describe sheafified maps and the counit on images of sections. The instance `commRingTensorSheafificationStructureSheafObj` makes the sections of the structure sheaf a commutative ring.

The module docstring also announces the resulting commutativity constraint for the tensor powers of L; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerConstraints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 12 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorPower.braidingScalar_eq_id`, `Stacks.SheafOfModules.TensorPower.commutativity_self`, `Stacks.SheafOfModules.TensorPower.tensorSheafBraiding_tensorPower_self_eq_refl`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
