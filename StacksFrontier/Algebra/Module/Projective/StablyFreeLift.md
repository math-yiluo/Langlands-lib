# Lifting finite stably free modules through a quotient

Module `StacksFrontier.Algebra.Module.Projective.StablyFreeLift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I ⊆ R be an ideal in a commutative ring such that 1 + x is a unit for every x ∈ I. For a finite stably free R ⧸ I-module E, `exists_isStablyFree_lift` gives a finite stably free R-module M and an R ⧸ I-linear equivalence M ⧸ I • ⊤ ≃ E. The lift lies in `ModuleCat.{max u v} R`, where R : Type u and E : Type v.

Choose a finite free complement N with E × N free, and bases for the two free modules. Lift the coordinate projection onto N and its section to maps between finite free R-modules. Their composite on the lifted complement is the identity modulo I, so by the private lemma `isUnit_of_mod_quotient_id` its determinant differs from 1 by an element of I and the composite is invertible. Correct the lift of the section by the inverse of the composite. The kernel P of the resulting split surjection is finite, and `P × (κ → R)` is free, with κ the basis index of N, so P is stably free. Reducing modulo I and taking the first component gives a surjection P → E whose kernel is I • ⊤, which identifies P ⧸ I • ⊤ with E.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/Projective/StablyFreeLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `ideal_le_jacobson_bot`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
