# A compact generator for the quasi-coherent derived category of an affine scheme

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.AffineQuasiCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All derived categories here are the locally small models. For an affine scheme `X`, `Stacks.Duality.AffineGeneration.affineComparison` is the equivalence from the derived category of modules over its global sections to the derived category of sheaves with quasi-coherent cohomology on `X`. It composes the equivalence of Γ(X, ⊤)-modules with quasi-coherent sheaves on Spec Γ(X, ⊤), read on derived categories, the transport of quasi-coherent sheaves along X ≅ Spec Γ(X, ⊤) (`qcohEquivOfSchemeIso`), and the comparison of D(QCoh(𝒪_X)) with D_QCoh(𝒪_X). The functor is additive and compatible with shifts.

The regular module placed in degree zero is compact and its shifts detect all cohomology. Transporting that object along the equivalence (`isWeakTriangulatedGenerator_singleton_map_of_equivalence`) gives `exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine`: one compact object P of D_QCoh(𝒪_X), the structure sheaf in degree zero, generates in the sense that an object right orthogonal to all shifts of P is zero. It is shown compact, not perfect.

The module docstring also announces compact generation of D(A) and of D_QCoh(𝒪_X) in the `IsCompactlyGenerated` form and the resulting right adjoints (Tags 0A9E and 0CR0); none of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09IS](https://stacks.math.columbia.edu/tag/09IS) | `exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine` | FOR AN AFFINE SCHEME ONLY, and with the generator exhibited as a COMPACT rather than a perfect object. The source's induction over the quasi-compact opens, Tag 08DR, is available and so is its generation step, but two of its inputs are not: Tag 09IQ at a quasi-compact quasi-separated scheme (the library has only the affine case, Stacks.DerivedQCoh.OpenLift.exists_isPerfectComplex_retract_restrict_of_isPerfect; the source deduces the rest from Tag 09IM, needing Tags 08EK and 08EH, none of the three being present), and the implication perfect implies compact of Tag 09M1, which the source draws from the Hom formula of Tag 08DQ, absent. The generator here is the image of the regular module in degree zero under the comparison of Tag 06Z0, that is the structure sheaf in degree zero, which is the source's generator for an affine scheme; that it is perfect as well as compact is Tag 07LT carried across Tag 06Z0, which is not done here because the library's statement of the affine case of Tag 09M1, AlgebraicGeometry.isCompactObject_iff_isPerfect_spec, is pinned to CategoryTheory.HasDerivedCategory.standard and so speaks of a different derived category. Compactness is what the consumers of the tag ask for |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/AffineQuasiCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 10 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Duality.AffineGeneration.exists_isTriangulated_rightAdjoint_derivedQuasiCoherentι_of_isAffine`, `Stacks.Duality.AffineGeneration.exists_isTriangulated_rightAdjoint_qcqsRestrictedDerivedPushforward_of_isAffine`, `Stacks.Duality.AffineGeneration.isCompactlyGenerated_derivedCategory_moduleCat`, `Stacks.Duality.AffineGeneration.isCompactlyGenerated_derivedQuasiCoherent_of_isAffine`, `Stacks.Duality.AffineGeneration.isCompactlyGenerated_quasiCoherentDerivedCategory_of_isAffine`, `Stacks.Duality.AffineGeneration.isLeftAdjoint_derivedQuasiCoherentι_of_isAffine`, `Stacks.Duality.AffineGeneration.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
