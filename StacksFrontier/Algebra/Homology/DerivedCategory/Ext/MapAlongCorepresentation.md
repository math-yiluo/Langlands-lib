# Ext comparison along a corepresenting morphism

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Ext.MapAlongCorepresentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R : A ⥤ B be an additive exact functor between abelian categories with Ext groups. For u : Y → RX, `Stacks.Cohomology.ExtComparison.extMapAlong` maps Extⁿ(X,M) to Extⁿ(Y,RM) by applying R and precomposing with u viewed in degree zero. It commutes with postcomposition, with the connecting map of a short exact sequence, and with precomposition across a square u₁ followed by Rz equal to y followed by u₂ (`extMapAlong_mk₀_comp`).

If A has enough injectives, R preserves injectives, and f ↦ R(f) ∘ u is bijective on Hom(X,M) for all M, `extMapAlong_bijective` shows that this map is bijective for every M and n ≥ 0. The degree-zero case is the Hom hypothesis. The induction uses the exact Ext sequences of an injective presentation and its image and the vanishing for injective targets in the required positive degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Ext/MapAlongCorepresentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
