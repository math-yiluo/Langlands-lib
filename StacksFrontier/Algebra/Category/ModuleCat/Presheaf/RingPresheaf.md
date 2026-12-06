# The presheaf of rings underlying a presheaf of commutative rings

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RingPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.ringPresheaf O` is the presheaf of rings obtained from a presheaf `O : Cᵒᵖ ⥤ CommRingCat` on a category `C` by composing with the forgetful functor to `RingCat`. The rings and restriction homomorphisms are unchanged, with only their commutative-ring structure forgotten by the target category. The abbreviation is exported as `Stacks.PresheafOfRings.ringPresheaf` and `AlgebraicGeometry.SheafOfModules.ringPresheaf`.

The module docstring also announces a congruence lemma for scalar multiplication; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/RingPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.smul_congr_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
