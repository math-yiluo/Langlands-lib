# Algebraic upper shriek from a polynomial presentation

Module `StacksFrontier.RingTheory.Dualizing.UpperShriek.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Dualizing.PolynomialPresentation` factors a ring map `R → A` through a polynomial ring `P` in finitely many variables and a surjection `P → A`. The first map is flat (`Dualizing.PolynomialPresentation.flat_C`) and the second is finite (`Dualizing.PolynomialPresentation.finite_toRingHom`). `Dualizing.nonempty_polynomialPresentation` obtains such a presentation for a ring map of finite type.

For a presentation `p`, `Dualizing.PolynomialPresentation.derivedExtension` implements `K ↦ K ⊗ᴸ_R P` by degreewise extension, using flatness. With `n` variables, `Dualizing.PolynomialPresentation.upperShriekFunctor` sends `K` to `RHom_P(A, K ⊗ᴸ_R P)[n]`, with `RHom_P(A, −)` given by `Dualizing.derivedHom` (`Dualizing.PolynomialPresentation.upperShriekFunctor_obj`, by definition); rings are in one universe and modules in `max v u`. No independence of the chosen presentation is asserted here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/UpperShriek/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.PolynomialPresentation.finiteType`, `Dualizing.PolynomialPresentation.toAlgHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
