# Transport of extension-stable properties

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.Devissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme. `isZero_terminal`: the terminal object `⊤_ X.Modules` of the category of `𝒪_X`-modules is a zero object; `isCoherent_terminal`: it is coherent.

`property_of_iso`: let P be any property of `𝒪_X`-modules that holds for `⊤_ X.Modules` and is stable under extensions, meaning that for every short exact sequence with three coherent terms, P of the outer terms gives P of the middle term. If `e : F ≅ G` and F is coherent with P F, then P G. Proof: the complex `F ⟶ G ⟶ ⊤_ X.Modules`, with first map e, is short exact with coherent terms, so stability under extensions applied to P F and P of the zero module gives P G.

Thus no separate isomorphism invariance is needed in the dévissage criterion of Tag 01YG. The module docstring's filtration data `HasIdealDevissage` and the conditional form of Tag 01YG are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/Devissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.CoherentDevissage.HasIdealDevissage`, `Stacks.AlgebraicGeometry.CoherentDevissage.property_of_forall_hasIdealDevissage`, `Stacks.AlgebraicGeometry.CoherentDevissage.property_of_hasIdealDevissage`, `Stacks.AlgebraicGeometry.CoherentDevissage.property_of_monoChain`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
