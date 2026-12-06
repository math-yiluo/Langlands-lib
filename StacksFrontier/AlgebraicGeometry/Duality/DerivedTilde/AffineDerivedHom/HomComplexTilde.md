# Global sections of the affine internal Hom complex

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineDerivedHom.HomComplexTilde`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and R-modules M, N, `affineInternalHomSheafPackage` expresses the sections of the internal Hom sheaf between M̃ and Ñ on Spec R over each open as morphisms between the restrictions. `affineInternalHomTildeIso` identifies this sheaf with Hom_R(M, N)~ when M is finitely presented (Tag 01I8).

For arbitrary cochain complexes P, L of R-modules, `cochainFamilyLinearEquiv` writes degree-n Hom cochains as families P^{-q} ⟶ L^{n-q} for q ∈ ℤ. `affineHomSectionsLinearEquiv` identifies degree-n global sections of the sheaf Hom complex of P̃ and L̃ with such Hom cochains, using full faithfulness of `tildeTop`, sheafification followed by sections over the whole space. It intertwines the Hom differentials componentwise, by `affineHomSectionsLinearMap_δ`, yielding `affineHomSectionsComplexIso`. No finite-presentation hypothesis is imposed for this global-sections comparison.

`fromTildeΓComplex` assembles the affine counit on the terms of a sheaf complex, and `tildeΓComplexIso` makes it invertible when each degreewise counit is invertible. These are ordinary cochain-complex comparisons, not a general derived internal Hom comparison. The complex-level comparison SheafHom^•(P̃, L̃) ≅ (Hom^•_R(P, L))~ that the module docstring announces, with its normalization, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDerivedHom/HomComplexTilde.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 17 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.affineHomCanonicalDegreeIso`, `AlgebraicGeometry.affineHomCanonicalDegreeIso_inv_sections`, `AlgebraicGeometry.affineHomComplexTildeIso`, `AlgebraicGeometry.affineHomComplexTildeIso_inv_toOpen`, `AlgebraicGeometry.affineHomDegreeTildeIso`, `AlgebraicGeometry.affineTildeCoproductIso`, `AlgebraicGeometry.isIso_fromTildeΓ_sheafHomComplex`, `AlgebraicGeometry.productCoproductIsoOfFiniteSupport`, `AlgebraicGeometry.tildeC_support_subset`, `AlgebraicGeometry.tildeHom_ext_globalSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
