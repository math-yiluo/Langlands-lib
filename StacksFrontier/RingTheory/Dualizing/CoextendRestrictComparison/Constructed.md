# The right derived comparison for constructed coextension

Module `StacksFrontier.RingTheory.Dualizing.CoextendRestrictComparison.Constructed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism `f : A →+* B` of commutative rings in one universe, with modules in universe `max v u` and arbitrary models of the two derived categories, `AnyModel.derivedHomUnit f` is the total-derived unit from degreewise coextension of scalars followed by localization to `Qh ⋙ AnyModel.derivedHom f`, the constructed total right derived functor of coextension of scalars. The instance `AnyModel.derivedHom_isRightDerivedFunctor` records that `AnyModel.derivedHom f` is a right derived functor for this unit with respect to quasi-isomorphisms.

The module docstring announces the comparison of Tag 0A71 with `RHom_A(B, -)` and the identification of its cohomology with Ext; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/CoextendRestrictComparison/Constructed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.derivedHomHomologyLinearEquivExt`, `Dualizing.restrictDerivedHomIsoDerivedHomAlong`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
