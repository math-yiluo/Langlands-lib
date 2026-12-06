# Stalks and lengths for the structure sheaf of a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.ClosedSubscheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `i : Z → X`, a module M on Z, and z ∈ Z, `stalkPushforwardComparison` sends the germ of a section over the inverse image of a neighbourhood of i(z) to its germ at z. It is linear for the scalar map `𝒪_{X,i(z)} → 𝒪_{Z,z}`. If i induces the topology of Z, inverse images of neighbourhoods are cofinal, so `bijective_stalkPushforwardComparison` gives bijectivity.

For M = 𝒪_Z and i again inducing, combining this comparison with the identification of the module and ring stalks gives `stalkPushforwardStructureSheafLinearEquiv`. The isomorphism yields `length_stalk_pushforwardStructureSheaf`: the lengths of `(i_*𝒪_Z)_{i(z)}` and `𝒪_{Z,z}` agree, both as modules over `𝒪_{X,i(z)}`. No finite-length hypothesis is imposed.

For a closed immersion, the module stalks off the image vanish and those on it are nonzero by comparison with the local rings of Z. Thus `supp_pushforwardStructureSheaf` identifies the support with i(Z). If X is locally Noetherian, `isCoherent_pushforwardStructureSheaf` gives coherence by the coherent quotient criterion.

The module docstring announces Tag 02QY, the equality of the cycle of a closed subscheme with the cycle of its structure sheaf, and the multiplicity comparison behind it; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/ClosedSubscheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 14 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_cycleAssociatedToCoherentSheaf`, `Stacks.Chow.schemeDeltaDimension_reducedSupport_pushforwardStructureSheaf_le`, `Stacks.Chow.sheafMultiplicity_pushforwardStructureSheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
