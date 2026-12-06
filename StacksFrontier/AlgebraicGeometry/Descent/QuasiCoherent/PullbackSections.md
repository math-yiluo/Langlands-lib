# Composition of pullback–pushforward adjunction units

Module `StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For morphisms of schemes `f : X ⟶ Y`, `g : Y ⟶ Z`, a module M on Z, and units of the pullback–pushforward adjunctions denoted by η, `AlgebraicGeometry.pullbackComp_unit` identifies two maps from M to (f ≫ g)_* f^* g^* M. One applies η_{f ≫ g} and transports the pullback through (f ≫ g)^* M ≅ f^* g^* M; the other applies η_g, then g_* η_f, and transports g_* f_* to (f ≫ g)_*. This follows by conjugating the unit of the composite adjunction along the pullback comparison. The equation is for arbitrary modules and does not require quasi-coherence.

The module docstring announces the presheaf of pullback sections of a quasi-coherent module and the unit at an identity; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/PullbackSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 1 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
