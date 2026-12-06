# Additive functors preserving strictly perfect complexes

Module `StacksFrontier.Algebra.Homology.StrictlyPerfectApproximationLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An additive functor between categories of modules on ringed spaces that takes the structure module to an isomorphic copy of the target structure module takes direct summands of finite free modules to direct summands of finite free modules (`StrictlyPerfect.isDirectSummandOfFiniteFree_map`). The proof carries a chosen retract across the functor and composes it with the retract into the biproduct of the images of the summands. No exactness assumption is needed. Applied termwise, the functor preserves strictly perfect complexes (`StrictlyPerfect.isStrictlyPerfect_map`): it also takes zero terms to zero terms, so the complex stays bounded. In these results the module universe is the ring universe, while the carrier universe is independent.

For a continuous functor of sites and a morphism `φ` of sheaves of rings into the pushforward of a sheaf of rings, pushforward of sheaves of modules along `φ` is additive (`Stacks.SheafOfModules.additive_pushforward`). If `φ` is an isomorphism, the canonical map from the source unit to the pushforward of the target unit is an isomorphism (`Stacks.SheafOfModules.isIso_unitToPushforwardObjUnit`): on the underlying presheaves, it is `φ` itself.

The module docstring announces the local shrinking induction, the local approximation theorem and pseudo-coherence on a ringed space; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/StrictlyPerfectApproximationLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 4 are kept. The 46 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
