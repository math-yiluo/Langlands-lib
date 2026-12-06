# Twisted inverse image of the structure sheaf on projective space

Module `StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be an affine scheme, n ≥ 0 and f : ℙⁿ_S → S the structure morphism. The right adjoint a of Rf_* : D_QCoh(𝒪_{ℙⁿ_S}) → D_QCoh(𝒪_S) sends 𝒪_S in degree zero to 𝒪(−n−1)[n] (`dualizingTwist`): `nonempty_twistedInverseImage_derivedStructureSheaf_iso` gives an isomorphism a(𝒪_S) ≅ 𝒪(−n−1)[n]. This is the case of projective space over an affine base of Tag 0A9W, not the theorem for a general base or a projective bundle. The derived categories are the locally small models, set as local instances.

The comparison map `dualizingTwistComparison` is adjoint to the trace isomorphism Rf_*(𝒪(−n−1)[n]) ≅ 𝒪_S (`dualizingTwistTrace`). For each shift of 𝒪(−i), 0 ≤ i ≤ n, composition with it is a bijection on maps out of that shift (`bijective_comp_dualizingTwistComparison_hom`). For 0 < i ≤ n both sides vanish, by the vanishing of Rf_* on the twists of degrees −n, …, −1 and by tensoring with the invertible twist 𝒪(i). For i = 0, Rf_* is bijective on maps out of 𝒪_X[0]⟦q⟧, because the unit 𝒪_S[0]⟦q⟧ → Rf_*(𝒪_X[0]⟦q⟧) is invertible (`isIso_shiftUnitToDerivedPushforward`); this is shown without computing the unit, from an abstract isomorphism Rf_*(𝒪_X[0]) ≅ 𝒪_S[0] and the commutativity of endomorphisms of the structure sheaf (`isIso_of_surjective_comp_map`). The case n = 0 is treated separately, f being an isomorphism (`isIso_projectiveSpaceOver_zero`). The cone of the comparison has quasi-coherent cohomology and is bounded below, so the detection by twists of `TwistGeneration` forces it to be zero. This proves that the comparison itself is invertible (`isIso_dualizingTwistComparison`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpace/TwistedInverseImageStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 43 declarations of the source file 42 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.ProjectiveSpace.nonempty_twistedInverseImage_derivedStructureSheaf_obj_iso_single`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
