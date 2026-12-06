# Restriction to a fibre from a neighbourhood

Module `StacksFrontier.AlgebraicGeometry.Fibres.SectionsFromFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If an open `W ⊆ X` contains the set-theoretic fibre of `f : X ⟶ S` over s, its pullback along the scheme-theoretic fibre inclusion is the whole fibre (`Stacks.AlgebraicGeometry.Fibres.fiberι_preimage_eq_top_of_preimage_subset`), since every point of the scheme-theoretic fibre maps to a point over s. In particular this applies to `W = f⁻¹U` whenever `U ∋ s` (`fiberι_preimage_preimage_eq_top`).

`ExtendsOverNeighbourhood f s e` says that a function e on the scheme-theoretic fibre is the restriction of a section of 𝒪_X over `f⁻¹U` for some open U ∋ s. It is only a definition.

The special cases of this extension property announced in the module docstring (preconnected fibres, closed points for affine, finite or closed morphisms) are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Fibres/SectionsFromFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 3 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Fibres.exists_mem_and_preimage_le`, `Stacks.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_isAffineHom`, `Stacks.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_isClosedMap`, `Stacks.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_isFinite`, `Stacks.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_isIdempotentElem`, `Stacks.AlgebraicGeometry.Fibres.extendsOverNeighbourhood_of_universallyClosed`, `Stacks.AlgebraicGeometry.Fibres.isClosedImmersion_fiberι`, `Stacks.AlgebraicGeometry.Fibres.surjective_appLE_of_surjective_app`, `Stacks.AlgebraicGeometry.Fibres.surjective_fiberι_appLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
