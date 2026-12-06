# Left exactness of flat module pullback

Module `StacksFrontier.AlgebraicGeometry.Modules.CoherentPullbackPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat morphism of schemes `f : X ⟶ Y` (`[Flat f]`), `AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat` proves that module pullback f* preserves finite limits. The scheme stalk maps are flat, so the left exactness theorem for module pullback on the underlying ringed spaces applies.

The module docstring announces the coherence of a fibre product with the pushforward of a coherent submodule (Tag 07TT); the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/CoherentPullbackPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isCoherent_pullback_pushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
