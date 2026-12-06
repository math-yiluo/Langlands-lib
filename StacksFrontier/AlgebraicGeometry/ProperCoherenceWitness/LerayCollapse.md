# Derived pushforward of a sheaf acyclic for the first morphism

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.LerayCollapse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms of schemes π : Y → Z and g : Z → S, with no further hypothesis on them, and an `𝒪_Y`-module F whose higher direct images Rᵖπ_*F vanish for p > 0 (in Mathlib's ℕ-indexed `Functor.rightDerived`), `rightDerivedPushforwardCompObjIso` gives Rⁿ(π ≫ g)_*F ≅ Rⁿg_*(π_*F) for every n. This is the degenerate case of the relative Leray spectral sequence (Stacks, Tag 01F6, cited in the docstring); no spectral sequence is constructed. The proof applies `Stacks.RightDerivedComp.objIsoOfAcyclicImage`, using that π_* carries injective modules to g_*-acyclic ones (`ClosedImmersionRelativeLeray.rightAcyclic_pushforward_pushforward_obj_of_injective`), and identifies g_* ∘ π_* with (π ≫ g)_*.

`isCoherent_rightDerived_pushforward_pushforward_of_isZero` and `forall_isCoherent_rightDerived_pushforward_pushforward_of_isZero` transport coherence across this isomorphism, in one degree or in all degrees: if Rⁿ(π ≫ g)_*F is coherent, so is Rⁿg_*(π_*F). `isCoherentPlus_of_isCoherent` passes coherence of Rⁿg_*M from the ℕ-indexing to the ℤ-indexed `Functor.rightDerivedPlus` at degree n.

The module docstring also announces the all-degree coherence statement in the ℤ-indexing; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceWitness/LerayCollapse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperCoherenceWitnessLeray.forall_isCoherentPlus_rightDerived_pushforward_of_isZero`, `Stacks.AlgebraicGeometry.ProperCoherenceWitnessLeray.isCoherent_of_isCoherentPlus`, `Stacks.AlgebraicGeometry.ProperCoherenceWitnessLeray.isZero_rightDerived_of_isZero_rightDerivedPlus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
