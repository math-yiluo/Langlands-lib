# Restriction and algebra pullback along an open immersion

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecOpenRestriction.RestrictAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `j : U ⟶ T` be an open immersion and B a sheaf of commutative 𝒪_T-algebras. `restrictAlgebra j B` is the restriction of B to U: its sections over an open W of U are those of B over j(W), with structure map through `restrictAlgebraStructureMap j`, whose sections are the inverses of `Scheme.Hom.appIso`. Its underlying module is Mathlib's restriction of the underlying module of B, so it is quasi-coherent when B is (`isQuasicoherent_restrictAlgebra`).

`algebraPullbackIsoRestrictAlgebra` identifies the base change `(algebraPullback j).obj B` with `restrictAlgebra j B` as algebra sheaves. In the pushout square defining the base change, the structure map `j⁻¹𝒪_T ⟶ 𝒪_U` is an isomorphism (from the file on the inverse image along an open immersion), so the other leg, from the inverse image of B, is one too (`isIso_algebraPullbackMap_app_of_isOpenImmersion`). The two inverse images, sheafified and naive, are compared only through the canonical isomorphism of left adjoints `inverseImageUniq j`, and compatibility with the structure maps follows from `inverseImageUniq_inv_comp_inverseImageStructureMap` and `restrictAlgebraStructureMap_comp_naive`.

Consequences: `isQuasicoherent_algebraPullback_of_isOpenImmersion` (the base change of a quasi-coherent algebra along an open immersion is quasi-coherent, Tag 01LX(2) in this case), and conversely `isQuasicoherent_restrict_underlyingModule` (if the base change is quasi-coherent, so is the restriction to U of the underlying module of B).

The module docstring also lists a lemma stating that the underlying module of the restriction is the restriction of the underlying module; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecOpenRestriction/RestrictAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.underlyingModule_restrictAlgebra`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
