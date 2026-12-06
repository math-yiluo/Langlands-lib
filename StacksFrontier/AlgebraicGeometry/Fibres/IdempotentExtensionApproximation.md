# Extending idempotent functions from a proper fiber

Module `StacksFrontier.AlgebraicGeometry.Fibres.IdempotentExtensionApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper morphism f : X ⟶ S and s ∈ S, `extendsOverNeighbourhood_of_isProper` states that any idempotent in Γ(Xₛ, 𝒪) extends to a section of 𝒪_X over f⁻¹(U) for some open neighbourhood U of s (`ExtendsOverNeighbourhood`); equivalently it is in the image of the stalk (f_*𝒪_X)ₛ. No Noetherian assumption on S is needed, and only the extension is asserted, not its idempotence. The locally Noetherian case is the imported `Stacks.FormalFunctions.extendsOverNeighbourhood_of_isLocallyNoetherian`.

The theorem `extendsOverNeighbourhood_of_noetherianCase` proves the conclusion for any proper f, assuming it for proper morphisms over locally Noetherian bases. It first restricts to an affine open neighbourhood of s, using `extendsOverNeighbourhood_of_isPullback`: for a pullback square whose vertical maps are open immersions, the extension property passes from the restricted morphism to f. Over the affine base, the imported `exists_isLimit_isProper_finiteType_arrow` writes f as a cofiltered limit of proper morphisms with affine transition maps, whose targets are of finite type over Spec ℤ, hence locally Noetherian. The residue spectra and the corresponding fibres form limit diagrams (`residueSpecConeIsLimit`, `fiberConeIsLimit`); the transition maps of the fibres are affine by `isAffineHom_pullback_map`, which says that the map induced on pullbacks by a morphism of cospans with affine components is affine. The idempotent therefore comes from an idempotent on the fibre of one stage. The hypothesis extends it there, and `extendsOverNeighbourhood_of_commSq` carries the extension along the commuting square from that stage to f.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0G7X](https://stacks.math.columbia.edu/tag/0G7X) | `extendsOverNeighbourhood_of_isProper` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Fibres/IdempotentExtensionApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 71 declarations of the source file 70 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Fibres.fiberCone_π`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
