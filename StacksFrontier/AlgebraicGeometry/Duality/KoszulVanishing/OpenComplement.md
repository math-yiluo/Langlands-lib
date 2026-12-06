# Koszul vanishing on the union of principal opens

Module `StacksFrontier.AlgebraicGeometry.Duality.KoszulVanishing.OpenComplement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite sequence f₁, …, f_r in a commutative ring A, let U = D(f₁) ∪ … ∪ D(f_r) ⊆ Spec A. `Stacks.Koszul.OpenComplement.acyclic_restrict_tilde_extend_seqComplex` proves that the termwise sheafified Koszul complex restricts to an acyclic complex on U. At a point of D(a), multiplication by a on a module M induces an isomorphism on the stalk of M^~, by `Stacks.Koszul.OpenComplement.isIso_stalkFunctor_map_tilde_map_smul_id`, and each point of U lies in some D(f_i). Multiplication by f_i on the Koszul complex is homotopic to zero, so the identity of the resulting stalk complex is null-homotopic and its cohomology vanishes. Stalks detect acyclicity. `Stacks.Koszul.OpenComplement.isZero_derivedRestrict_koszulObject` then gives vanishing of the restricted derived object, at any models `HasDerivedCategory.{w}` of the two derived categories. The sequence need not be regular.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/KoszulVanishing/OpenComplement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
