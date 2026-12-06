# Constructing the normalized dualizing sheaf

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedDualizingConstruction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a rational singularity situation `S` (Situation [Stacks, Tag 0B4W]) with modification `f : X → Spec A` and a dualizing module `ω_A` of `A`, assume `f^!ω_A` (`S.relativeDualizingComplex ωA`) is a dualizing complex on `X`. Then `isZero_homology_relativeDualizingComplex_and_isCoherent` shows that it has zero cohomology in every degree other than zero and coherent cohomology in degree zero. The scheme `X` is integral, locally Noetherian, of dimension two and Cohen–Macaulay (`isCohenMacaulay_X`, [Stacks, Tag 0B3D]), so `f^!ω_A` is a coherent module in one degree `n` ([Stacks, Tag 0AWT]). The bound `n ≤ 0` comes from another file; `zero_le_of_iso_singleFunctor` proves `n ≥ 0`: duality and the vanishing of `H¹(X, 𝒪_X)` give `Γ(X, M) = 0`, hence `f_*M = 0`; as `f` is an isomorphism over the punctured spectrum, the stalk of `M` at the generic point vanishes, while it is a dualizing module over a local ring and so nonzero (`Stacks.Duality.nontrivial_of_isDualizingComplex_single`).

`normalizedDualizingSheaf` is `H⁰(f^!ω_A)`; `normalizedDualizingSheafIso` is the isomorphism `f^!ω_A ≅ H⁰(f^!ω_A)[0]`, and `dualizingNormalizationOfIsDualizingComplex` packages them as a dualizing module on `X` normalized relative to `ω_A` ([Stacks, Remark 0B4R]). The assumption that `f^!ω_A` is dualizing is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/NormalizedDualizingConstruction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
