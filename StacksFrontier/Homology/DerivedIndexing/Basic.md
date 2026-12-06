# Two indexings of right derived functors

Module `StacksFrontier.Homology.DerivedIndexing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` be an additive functor between abelian categories, with enough injectives in `C` and derived categories for `C` and `D`. `rightDerivedIso` is a natural isomorphism `F.rightDerived n ≅ F.rightDerivedPlus (n : ℤ)` for `n : ℕ`, between Mathlib's `RⁿF` and the degree-`n` cohomology of the bounded below derived functor on objects placed in degree zero. It is the composite of `rightDerivedIsoRes` and the inverse of `rightDerivedPlusIsoRes`, which identify the two sides with cohomology of `F` on the same chosen injective resolution, extended by zero to `ℤ`; on the integer side the unit of right derivation is invertible on that resolution. The comparison transports vanishing (`isZero_rightDerived_obj_iff`, `isZero_rightDerivedPlus_obj_iff`). When `F` is left exact, `rightAcyclic_iff_forall_nat` identifies right acyclicity with the vanishing of all `RⁿF`, `n > 0`.

`singleDeltaFunctorStructure` takes a short exact sequence in `C` to the corresponding distinguished triangle of degree-zero objects in the bounded below derived category. Composing with the bounded below derived functor gives `derivedDeltaFunctorStructure`, and `canonicalδ` is the connecting arrow of the cohomology sequence of its triangles. `rightDerivedPlusDeltaFunctor` is the δ-functor of the `F.rightDerivedPlus n`, for any such triangle structure `h` and connecting arrows `δ` given with a proof `hδ` that they are those of the cohomology sequence. `rightDerivedDeltaFunctor` transfers it to the `F.rightDerived n` through `deltaFunctorOfNatIso`, which conjugates the connecting maps by the comparison isomorphisms. `rightDerivedDeltaFunctorOfEnoughInjectives` takes `h = derivedDeltaFunctorStructure F` and `δ = canonicalδ F`.

The isomorphism `rightDerivedIso` is natural in objects of `C` only; the module docstring also announces a construction of the morphism of derived functors induced by a natural transformation `F₁ ⟶ F₂` and the naturality of `rightDerivedIso` in `F`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedIndexing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 58 declarations of the source file 42 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
