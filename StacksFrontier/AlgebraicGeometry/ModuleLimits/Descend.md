# The faithfulness condition for affine pushforward

Module `StacksFrontier.AlgebraicGeometry.ModuleLimits.Descend`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `AffinePushforwardFaithful` says that for every affine morphism of schemes `f : X ⟶ Y` (in a fixed universe) and any two maps `g h : M ⟶ N` between quasi-coherent modules on `X`, `(pushforward f).map g = (pushforward f).map h` implies `g = h`; its docstring calls this part of Tag 01SB. The file defines the condition only and does not prove it.

The module docstring announces descent of finitely presented modules through a cofiltered limit (Tag 01ZR (1)) and the lemmas leading to it; the file holds none of them, and the variables `D` and `c` it declares are unused.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ModuleLimits/Descend.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ModuleLimits.AffineCounitEpi`, `Stacks.AlgebraicGeometry.ModuleLimits.affineCounitEpi_of_affinePushforwardFaithful`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_epi_app_of_epi_desc`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_finitePresentation_epi_pullback`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_card_inputs`, `Stacks.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_inputs`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
