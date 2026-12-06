# Additive duality over a field

Module `StacksFrontier.AlgebraicGeometry.Duality.ProperOverFieldDuality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field and f : X → Spec k a quasi-compact quasi-separated morphism. The file defines `dualizingComplexOverField` as f^×(𝒪_{Spec k}), where the structure sheaf is in degree zero and f^× is the right adjoint to Rf_* on complexes with quasi-coherent cohomology (Tag 0A9E). The derived categories are the locally small models, set as local instances.

For such a complex K, `dualityDerivedHomAddEquiv` identifies maps from K to that object with maps from RΓ(X, K) to k[0] in the derived category of k-vector spaces, as abelian groups. The identification composes full faithfulness of the subcategory inclusion, the twisted inverse image adjunction, full faithfulness of derived global sections on the affine base, and the Leray comparison RΓ(X, −) ≅ RΓ(Spec k, Rf_* −) with RΓ(Spec k, 𝒪) ≅ k (`derivedGlobalSectionsStructureSheafIso`). Since k is injective as a k-module, `dualityAddEquivZero` identifies these maps with the k-linear maps H^0(X, K) → k, naturally under precomposition (`dualityAddEquivZero_naturality`). The shift isomorphisms `derivedCohomologyShiftIso` compare H^0(X, K⟦j⟧) with H^j(X, K). The comparison here is the degree-zero additive case of clause (4) of Tag 0BS2.

The module docstring also announces the duality in every degree, its specializations to proper morphisms and to K = 𝒪_X, its compatibility with shifts and the trace; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProperOverFieldDuality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 36 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
