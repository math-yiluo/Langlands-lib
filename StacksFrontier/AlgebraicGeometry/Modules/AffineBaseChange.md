# Pushforward of quasi-coherent modules along an affine morphism

Module `StacksFrontier.AlgebraicGeometry.Modules.AffineBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme morphism f, `pushforwardQcoh` restricts module pushforward to the full subcategories of quasi-coherent modules, using the preservation theorem `isQuasicoherent_pushforward_of_isAffineHom`. The file gives this functor only: the base-change morphism, affineness of a base-changed morphism and the quasi-coherence results that the module docstring lists are not in it, and invertibility of the base-change morphism is not proved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/AffineBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Modules.diagramBaseChange`, `Stacks.Modules.instIsAffineHomBaseChangeDiagramF'`, `Stacks.Modules.instIsQuasicoherentPullbackPushforward`, `Stacks.Modules.instIsQuasicoherentPushforwardPulledBack`, `Stacks.Modules.pushforwardQcoh_comp_ι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
