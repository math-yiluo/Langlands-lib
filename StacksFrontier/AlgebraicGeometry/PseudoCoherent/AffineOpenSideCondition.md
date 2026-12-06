# The structure-sheaf condition for composing with affine space

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffineOpenSideCondition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Pseudo-coherent ring maps contain the identities (`RingHom.pseudoCoherent_containsIdentities`), so any open immersion of schemes is pseudo-coherent (`pseudoCoherent_of_isOpenImmersion`, an instance) by Mathlib's criterion for morphism properties attached to ring-map properties. For affine schemes V and W, `pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_relative` considers a map q : V → W with the compatible finite-type algebra of global sections. It assumes that Γ(V,𝒪_V), as a module over itself, is pseudo-coherent relative to Γ(W,𝒪_W).

The result gives the structure-sheaf pushforward side condition of Stacks 09VA for 𝔸ⁿ_V viewed over W: for every closed immersion 𝔸ⁿ_V → 𝔸ᴺ_W over W, the pushforward of the structure sheaf is pseudo-coherent. The proof compares the coordinate algebra of this affine space with the polynomial ring over Γ(V,𝒪_V) and passes the module condition to that polynomial extension (Stacks 067D).

The module docstring also announces the side condition at an arbitrary affine open of an affine base, its version over pairs of affine opens, and Stacks 09VD without the standard-open hypothesis, and its notes mention restriction instances for pseudo-coherent morphisms; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineOpenSideCondition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrict_affineOpen`, `AlgebraicGeometry.Scheme.Modules.pushforwardStructureSheafPseudoCoherentOver_affineSpace_affineOpen`, `AlgebraicGeometry.Scheme.Modules.pushforwardStructureSheafPseudoCoherentOver_affineSpace_resLE`, `AlgebraicGeometry.pseudoCoherent_morphismRestrict`, `AlgebraicGeometry.pseudoCoherent_resLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
