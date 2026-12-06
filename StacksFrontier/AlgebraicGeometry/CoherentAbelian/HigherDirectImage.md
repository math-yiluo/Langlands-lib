# Coherence of the zeroth higher direct image

Module `StacksFrontier.AlgebraicGeometry.CoherentAbelian.HigherDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isCoherent_higherDirectImage_zero_iff`: for any morphism of schemes `f : X ⟶ S` (in an arbitrary universe) and any `𝒪_X`-module F, the zeroth higher direct image `R⁰ f_* F`, defined as `(pushforward f).rightDerivedPlus 0` applied to F, is coherent if and only if `f_* F` is.

Proof: the pushforward is left exact, so it is isomorphic to its zeroth right derived functor, and coherence is invariant under isomorphism.

There is no hypothesis of properness or local Noetherianity, and F need not be coherent; the equivalence alone gives coherence of neither side. The module docstring's statement for negative degrees and the coherence of all higher direct images under a proper morphism (Tag 02O5) are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentAbelian/HigherDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CoherentAbelian.isCoherent_higherDirectImage_of_neg`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
