# Finite free modules are pseudo-coherent

Module `StacksFrontier.Homology.PseudoCoherent.FiniteFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over an arbitrary ring `R`, `isModulePseudoCoherent_of_finite_free` shows that a finitely generated free `R`-module is pseudo-coherent in degree zero. Use the complex with that module in degree zero and zero elsewhere as a bounded-above finite free representative. Freeness and finite generation are separate hypotheses; the ring and carrier universes may differ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/FiniteFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.PseudoCoherence.isModulePseudoCoherent_of_isFiniteFree`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
