# Support of a pullback via skyscraper modules

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSkyscraper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : Y ⟶ X, the support of the pullback of a finite-type module sheaf is the inverse image of its support. The proof detects nonvanishing through maps from stalks.

`Stacks.Modules.schemeSkyscraper` constructs the module sheaf at a point z with value a module over the local ring at z. `pushforwardSkyscraperIso` identifies the pushforward of this sheaf at y with the skyscraper at f(y), whose value is restricted along the stalk map. On an open, the same membership condition indexes the sections, and naturality of germs identifies the scalar actions.

`Stacks.Modules.supp_pullback` takes a sheaf of modules F on X with `F.IsFiniteType` and equates the support of its pullback to f⁻¹(supp F). For a module V over the local ring at y, it compares maps from the pullback stalk to V with maps from the stalk of F at f(y) to V with restricted scalars. This bijection combines the stalk–skyscraper and pullback–pushforward adjunctions with the pushforward isomorphism.

A zero stalk at f(y) forces the endomorphisms of the pullback stalk to form a singleton, so that stalk is zero (`subsingleton_linearMap`, `subsingleton_of_subsingleton_endLinearMap`). For the reverse implication on vanishing, a nonzero stalk of F at f(y) is finite and surjects onto κ(f(y)). Composing with the residue-field map κ(f(y)) → κ(y), linear over the local ring at f(y) (`residueFieldMapRestrict`), gives a nonzero map, so the maps from the stalk of F at f(y) to κ(y) are not all equal. The bijection carries this to the maps from the pullback stalk to κ(y), so that stalk is nonzero.

The support equality is the pullback-support clause and is stated for finite-type sheaves of modules. Finiteness is used for the residue-field quotient.

Stacks Project, Tag 056J.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Support/PullbackSkyscraper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Modules.pushforwardSkyscraperNatIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
