# Comparing truncation levels by cohomology

Module `StacksFrontier.Algebra.Homology.DerivedCategory.TruncationLevelHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category with a chosen derived category. In a distinguished triangle of D(A), Hʲ inverts the second map when the first vertex has no cohomology in degrees j and j+1 (`isIso_homologyMap_mor₂`), and the first map when the third vertex has none in degrees j and j−1 (`isIso_homologyMap_mor₁`). Applied to the truncation triangle τ<b X ⟶ X ⟶ τ≥b X, the lemma for the first map gives `isIso_homologyMap_truncLTι_app`: τ<b X ⟶ X is an isomorphism on Hʲ for j < b.

For any t-structure on a triangulated category, `exists_distTriang_truncGE` compares lower truncations at a ≤ b. It asserts the existence of a connecting map making a distinguished triangle whose first vertex is the upper truncation below b of the lower truncation at a; its second and third vertices are the lower truncations at a and b, and the second arrow is their canonical comparison. This is the truncation triangle at b of the lower truncation at a, transported on its last vertex (`distTriang_of_iso_obj₃`).

In the standard t-structure on the derived category, the interval truncation τ<a+1(τ≥a X) has degree-a cohomology identified with Hᵃ(X) (`homologyTruncLTGEIso`), and `nonempty_iso_singleFunctor_truncLTGE` gives an isomorphism of that truncation with Hᵃ(X) placed in degree a. These two results carry an explicit `[IsTriangulated (DerivedCategory A)]` hypothesis. The module docstring also lists a cohomology statement for the truncation τ≤ and a natural isomorphism Hᵖ(τ≥ᵖτ≤ᵖK) ≅ Hᵖ(K); neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/TruncationLevelHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.TruncationLevel.isIso_homologyMap_truncLEι_app`, `Stacks.TruncationLevel.truncGELECompHomologyIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
