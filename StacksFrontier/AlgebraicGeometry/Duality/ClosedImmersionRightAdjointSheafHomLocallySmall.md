# Derived sheaf Hom for a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionRightAdjointSheafHomLocallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z → W be a pseudo-coherent closed immersion. In the locally small derived-category models assume Ri_* preserves quasi-coherent cohomology, and let a be right adjoint to the resulting functor D_QCoh(Z) → D_QCoh(W). `Stacks.Duality.LocallySmall.isDerivedSheafHomRightAdjoint_of_pseudoCoherent` identifies a(K) naturally with derived sheaf Hom with exact support Rℋom_{𝒪_W}(𝒪_Z,K), viewed on Z, for bounded-below K with quasi-coherent cohomology. It assumes the adjoint, and does not identify it on all unbounded complexes.

`closedImmersionPushforwardModelIso` compares pushforward induced by exact i_* and its total right derived functor. The mate of the counit under the exact-support adjunction defines `rightAdjointToDerivedSheafHom`. Both objects belong to D_QCoh(Z) by `derivedCategoryB_derivedSheafHomExactSupport_obj` for the sheaf Hom; the adjunctions make composition with the mate bijective on morphisms from every object of D_QCoh(Z), so Yoneda proves invertibility (`isIso_rightAdjointToDerivedSheafHom_app`).

The module docstring also announces the unconditional form of Tag 0A9X for the canonical restriction of Ri_*, the discharge of the Tag 0A9X hypothesis, and the Tag 0AA2 consequences; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointSheafHomLocallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 9 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Duality.LocallySmall.exists_isDerivedSheafHomRightAdjoint_of_fts_of_isAffine_unconditional`, `Stacks.Duality.LocallySmall.isDerivedSheafHomRightAdjoint_of_fts_closedImmersion`, `Stacks.Duality.LocallySmall.isDerivedSheafHomRightAdjoint_of_isClosedImmersion`, `Stacks.Duality.LocallySmall.tag0A9XHypothesis`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
