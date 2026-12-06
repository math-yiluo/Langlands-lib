# Ample invertible modules on projective schemes over an affine base

Module `StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProjectiveEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring A and a morphism `f : X → Spec A` satisfying `StacksIsProjective`, `exists_isRelativelyAmple_of_isProjective` gives an invertible module on X that is both f-ample and ample. The projective presentation supplies a relatively very ample module and quasi-compactness of f. Relative very ampleness then implies relative ampleness, which over the affine base is equivalent to ampleness on X. No Noetherian, adic completeness, or ideal hypothesis is required. Grothendieck's existence theorem for a projective morphism, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionProjectiveEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Algebraization.isEquivalence_completionFunctor_of_isProjective_of_vanishing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
