# Gluing a fixed twist on a relative projective spectrum

Module `StacksFrontier.AlgebraicGeometry.ChartTransNonNested.RelativeProj`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a sheaf of graded algebras on a scheme S, with relative projective spectrum presented by the charts Proj A(U) for affine opens U of S, and fix an integer n. The chart modules are the absolute twists 𝒪(n).

For nested affine opens W ≤ U, `pushNested` is a morphism of sheaves of modules on the relative spectrum, from the pushforward of 𝒪(n) on the chart of U to that on the chart of W. It is the pushed-forward unit of the restriction adjunction along the transition morphism, followed by `pushNestedTail`, built from the twist comparison along that morphism (`restrictTwistIso`) and pseudofunctoriality of pushforward. The tail is an isomorphism; over an open inside the inverse image of W the unit is a restriction map between two equal opens (`image_preimage_preimage_chart`), so `isIso_app_pushNested` gives invertibility on those sections. `cmpNested` reads this as a local isomorphism over the inverse image of W, linearity and naturality coming from the morphism.

Composition and agreement of local isomorphisms are stated through the generic predicates `IsComposite` and `AgreeOn`. `IsNestedCocycle A n` assumes that the comparisons compose along nested triples of affine opens of S; the file does not prove it. Under this hypothesis `cmpGen` extends the comparison to affine opens W, U whose inverse images are nested, which need not mean W ≤ U: the inverse image of W is covered by the inverse images of affine opens below W ⊓ U, over each of which `meetLoc` compares through that smaller chart, and these local comparisons agree on overlaps by the nested cocycle (`meetLoc_agreeOn`) and are glued. `cmpGen_comp` checks the composite law on the cover by inverse images of affine opens below a triple intersection, where all three comparisons factor through one chart.

`modelData` uses the pushforwards of the individual twists as models, with comparison and transition maps supplied by `cmpGen`; `gluedTwist` glues them to a module on the relative spectrum. For a chart whose morphism is an open immersion, `chartIso` identifies the restriction of the glued module with the absolute twist on that chart. Everything from `cmpGen` on takes the nested cocycle as a hypothesis. The construction is for one integer degree and supplies no multiplication or unit on a graded sheaf of twists.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartTransNonNested/RelativeProj.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 53 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ChartTransRelativeProj.modelPair_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
