# Restriction of a one-step dévissage to compatible principal opens

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.OneStep.Shrinking`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a one-step dévissage at x, `standardShrinkingOfOpens` builds a standard shrinking from principal opens V, U, T, W of the base, the source, the closed support scheme and the smooth auxiliary scheme. They contain the designated points, satisfy U ⊆ f⁻¹(V), T = i⁻¹(U) = π⁻¹(W) and W ⊆ g⁻¹(V), and the restricted smooth map W → V must be surjective.

The construction restricts the maps and modules, using `pullbackPushforwardResLEIso` to compare restriction of the closed pushforward with pushforward of the restricted module. `topologicalKrullDim_supp_resLE` transports the dimension of the fibre support, and the maximality of its local dimension at x, to the restricted morphism; `topologicalKrullDim_fiber_resLE` shows that a surjective restriction of a morphism with geometrically irreducible fibres keeps the fibre dimensions; `purelyTranscendental_resLE` transports the distinguished residue-field extension along the open immersion isomorphisms. The point equalities and the singleton fibre are inherited through the inclusions of the opens. The four opens and their compatibility are input, not chosen by this construction.

The existence results for standard shrinkings that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/OneStep/Shrinking.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 11 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_standardShrinking_base`, `AlgebraicGeometry.exists_standardShrinking_smooth`, `AlgebraicGeometry.exists_standardShrinking_smooth_inside`, `AlgebraicGeometry.exists_standardShrinking_source`, `AlgebraicGeometry.mem_preimage_of_apply_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
