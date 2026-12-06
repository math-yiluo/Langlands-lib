# Dualizing coextension under a finite ring map

Module `StacksFrontier.RingTheory.Dualizing.FiniteMapDualizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A →+* B` be a finite homomorphism of Noetherian rings, `K` a dualizing complex over `A`, and `RHom_A(B, K) = (derivedHom f).obj K` its derived coextension of scalars (Tag 0A70). Tag 0AX0 says that this is a dualizing complex over `B`; the file proves it with the homothety condition left as a hypothesis.

- `Dualizing.finiteCohomology_derivedHom_obj`: every cohomology module of `RHom_A(B, K)` is finite over `B`, since `K` is bounded below with finite cohomology and derived coextension along a finite map preserves this (Tag 0A72).
- `Dualizing.isDualizingComplex_derivedHom_of_finite_of_homothetyQuasiIso`: if moreover `IsDerivedHomothetyQuasiIso` holds for `RHom_A(B, K)`, it is a dualizing complex; finite injective dimension comes from that of `K`.
- `Dualizing.isDerivedHomothetyQuasiIso_of_end`: for an object `L` of the derived category of `B`-modules, if `End L ≃ₗ[B] B` and `Hom(L, L[n])` is zero for `n ≠ 0`, then `L` satisfies the homothety condition. For a bounded complex of injectives `J` representing `L`, the cohomology of the Hom complex is `B` in degree zero, through `endLinearEquivOfIso`, and zero elsewhere, by `isZero_homology_homComplexR_of_subsingleton`.
- `Dualizing.isDualizingComplex_derivedHom_of_finite_of_end`: the two combined, with the hypotheses on `End` and on `Hom(L, L[n])` for `L = RHom_A(B, K)`.
- `Dualizing.endLinearEquivOfIso`: conjugation by `X ≅ Y` is a `B`-linear equivalence `End X ≃ End Y`.
- `Dualizing.isZero_homology_homComplexR_of_subsingleton`: for a bounded below complex of injectives `J`, the degree-`n` cohomology of its `B`-valued Hom complex vanishes when every morphism `QJ ⟶ QJ[n]` is zero.

Tag 0AX0 itself is not proved: the homothety condition, or the two Hom computations, remain hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/FiniteMapDualizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
