# Relative pseudo-coherence and finite pushforward

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RelativeFinitePushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be locally of finite type over S and let π be a finite morphism from X to Y over S. For any derived module sheaf E on X with quasi-coherent cohomology, `Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward` shows that E is m-pseudo-coherent relative to S exactly when its derived pushforward to Y is.

The comparison uses derived sections over an affine open in Y and over its affine inverse image in X. Relative pseudo-coherence can be tested on compatible affine covers using these derived sections. The finite morphism gives the affine inverse images needed to pull the test covers back, and derived pushforward preserves quasi-coherence of cohomology in this setting. The per-pair step is `derivedSectionsPseudoCoherentOn'_preimage_iff`: for affine opens U ⊆ g⁻¹(V) of Y and V of S, the affine-pair condition for E at (π⁻¹(U), V) is equivalent to that for Rπ_* E at (U, V). It applies Stacks 0673 to the module-finite algebra Γ(Y, U) → Γ(X, π⁻¹(U)) over Γ(S, V), through the identification of RΓ(π⁻¹(U), E), with scalars restricted, with RΓ(U, Rπ_* E) (`nonempty_derivedPreimageSectionsIso`, `nonempty_derivedSectionsPushforwardIso`, isomorphisms for a fixed object only, not natural ones).

The derived categories are those of `HasDerivedCategory.standard`, made a local instance with raised priority; there is no global instance.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09UK](https://stacks.math.columbia.edu/tag/09UK) | `Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 2.1 | `Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward` | finite morphism, QCoh |
| SGA | 6 III 2.2 | `Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward` | special case |
| SGA | 6 IV 3.3.2 | `Scheme.Hom.isPseudoCoherentFrom_iff_derivedPushforward` | 3.3.2.3 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeFinitePushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
