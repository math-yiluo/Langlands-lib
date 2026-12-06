# Geometrically irreducible fibres from isomorphic dense opens

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`geometricallyIrreducible_fiber_iso_iff` transfers geometric irreducibility of the fibre over a point along an isomorphism of source schemes over a common base. `geometricallyIrreducible_morphismRestrict_of_forall` proves geometric irreducibility after restricting to an open of the base if each fibre at a point of that open is geometrically irreducible.

Let f : X → Y and f′ : X′ → Y be finite type over an irreducible base, with f′ geometrically irreducible. Suppose opens U ⊆ X and U′ ⊆ X′ are isomorphic over Y, and both traces at the chosen generic fibre are dense. `exists_open_geometricallyIrreducible_of_denseOpenIso` gives a nonempty base open on which f is geometrically irreducible. The proof shrinks the base until both traces are dense in each fibre, intersects the two nonempty base opens, and transfers geometric irreducibility between the isomorphic open traces and their ambient fibres by density. Density on both generic fibres is an explicit input. This assembles Steps E and F of Tag 0559.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ShrinkingAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
