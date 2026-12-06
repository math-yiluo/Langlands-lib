# Relative pseudo-coherence is invariant under isomorphism

Module `StacksFrontier.RingTheory.PseudoCoherentMap.Absolute`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite type algebra, `isRelativelyPseudoCoherentFrom_iff_of_iso` preserves relative pseudo-coherence from a specified degree under an isomorphism in its derived category. The test is by restriction along polynomial presentations: restriction transports the isomorphism, and the underlying degreewise pseudo-coherence condition is invariant under that isomorphism.

The module docstring announces that over a pseudo-coherent ring map relative and absolute pseudo-coherence agree (Stacks 0DHQ); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/Absolute.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 2 are kept. The 7 left out are not needed by the results for which the extract is made: `PseudoCoherence.isModulePseudoCoherent_of_finite_free`, `PseudoCoherence.isModulePseudoCoherent_restrictScalars_ringEquiv`, `PseudoCoherence.isPseudoCoherent_iff_of_iso`, `PseudoCoherence.isRelativelyPseudoCoherent_iff_of_iso`, `PseudoCoherence.relativelyPseudoCoherent_iff_pseudoCoherent`, `PseudoCoherence.selfRelativePseudoCoherentFrom_iff`, `PseudoCoherence.selfRelativePseudoCoherent_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
