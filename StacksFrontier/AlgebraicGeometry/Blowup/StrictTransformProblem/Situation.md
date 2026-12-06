# Strict-transform problems and their solutions

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformProblem.Situation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `StrictTransformProblem` consists of a quasi-compact and quasi-separated scheme S, a morphism f : X ⟶ S, a quasi-coherent module F on X, a quasi-compact open U ⊆ S, and a property P of pairs (morphism, module). The property must be invariant under isomorphisms of pairs (isomorphisms of source and target commuting with the morphisms, with the module isomorphic to the pullback of the other), and stable under strict transform: for any g : Y ⟶ T with T quasi-compact and quasi-separated, any quasi-coherent G on Y and any p : T ⟶ S with p⁻¹(U) quasi-compact, if P holds for (g, G) then it holds for the strict transform (`Stacks.Blowup.strictTransformMap`, `Stacks.Blowup.strictTransformModule`) along the blowup in any centre I on T whose closed immersion is of finite presentation and whose support is disjoint from p⁻¹(U).

`StrictTransformProblem.IsSolvable` asks for such a centre on S, disjoint from U, whose strict transform of (f, F) satisfies P. Nothing in the structure guarantees that a problem is solvable.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/Situation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.StrictTransformProblem.isSolvable_of_property`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
