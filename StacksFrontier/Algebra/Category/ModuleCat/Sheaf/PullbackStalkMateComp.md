# Stalk homomorphisms and pullback adjunctions under composition

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For scheme morphisms f : X → Y, g : Y → Z and x ∈ X, `Stacks.ModuleSkyscraper.stalkMap_hom_comp` identifies the ring homomorphism on stalks for g ∘ f with the composite 𝒪_{Z,g(f(x))} → 𝒪_{Y,f(x)} → 𝒪_{X,x}. It reads the composition identity for stalk morphisms on the underlying ring homomorphisms.

For two adjunctions and isomorphisms between their left and right adjoints, `Stacks.CategoryTheory.conjugateEquiv_inv_of_hom` says that a pair of conjugate forward maps has conjugate inverses, with the adjunctions exchanged. This follows by forming the conjugate isomorphism and taking its inverse. Applied to the pullback composition isomorphism it gives `conjugateEquiv_pullbackComp_hom`: its forward map corresponds to the inverse of the pushforward composition isomorphism.

The module docstring announces the compatibility of the full pullback stalk formula with composition, together with the scalar-change isomorphisms and the lemmas on mates and germ maps leading to it; none of these is in the file. References: [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096) and [Tag 0098](https://stacks.math.columbia.edu/tag/0098).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackStalkMateComp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 3 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
