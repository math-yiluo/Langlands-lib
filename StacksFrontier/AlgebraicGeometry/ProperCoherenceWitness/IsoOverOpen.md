# Stalk comparisons above the isomorphism locus of a morphism

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.IsoOverOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let π : Y → Z be a morphism of schemes and U an open of Z such that the restriction `π ∣_ U` is an isomorphism, and let y be a point of π⁻¹(U).

- `exists_preimage_le`: every open W containing y contains π⁻¹(V) for some open V containing π(y); V is the image of W ∩ π⁻¹(U) under the homeomorphism `π ∣_ U`.
- `exists_mem_preimage`: every point of U is π(y) for some y in π⁻¹(U).
- `isIso_stalkPushforward`: for an `𝒪_Y`-module M, the stalk comparison map of π_*M at y is an isomorphism, by `TopCat.Presheaf.isIso_stalkPushforward_of_exists_preimage_le` and the first item.
- `isIso_stalkMap`: the local ring map 𝒪_{Z,π(y)} → 𝒪_{Y,y} is an isomorphism, by comparison with the stalk maps of `π ∣_ U`.
- `surjective_stalkMap_comp`: for i : Z → X surjective on stalks, the local ring map of π ≫ i at y is surjective.
- `bijective_stalkPushforwardComparison_comp`: for i : Z → X inducing, the comparison `Stacks.Chow.stalkPushforwardComparison (π ≫ i) M y` is bijective, since the comparison of a composite is the composite of the comparisons and the one for an inducing map is invertible.
- `length_stalk_pushforward_comp`: for i inducing and surjective on stalks (a closed immersion, say), the length of the stalk of (π ≫ i)_*M at (π ≫ i)(y) over 𝒪_{X,(π ≫ i)(y)} equals the length of M_y over 𝒪_{Y,y}. The bijective comparison is semilinear over the surjective local ring map, so `Module.length_eq_of_surjective_of_addEquiv` applies. The docstring cites Stacks, Tag 0EE3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/IsoOverOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
