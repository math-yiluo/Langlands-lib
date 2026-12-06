# Functoriality of the degreewise map on bounded below homotopy categories

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianBaseChangeMapFunctoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For additive functors E, H : A ⥤ B between abelian categories, `mapPlus τ` applies a natural transformation `τ : E ⟶ H` degreewise on bounded below homotopy categories. The file proves that this is functorial in τ.

`mapPlus_app_hom` identifies the component of `mapPlus τ` at K, as a morphism of the ambient homotopy category, with that of `NatTrans.mapHomotopyCategory τ` at the underlying complex; it holds by definition. `mapPlus_id` and `mapPlus_comp` show that `mapPlus` sends the identity of E to the identity of `E.mapHomotopyCategoryPlus` and a composite τ ≫ τ' to `mapPlus τ ≫ mapPlus τ'`, both by extensionality and `rfl`. `mapPlusIso` turns an isomorphism `e : E ≅ H` into an isomorphism of the induced functors on K⁺, with `mapPlus e.hom` and `mapPlus e.inv` as its two directions.

The module docstring announces the degreewise image of a square, compatibilities with whiskering and with `mapHomotopyCategoryPlusCompIso`, and the pasting identity; the file holds none of these, only empty sections with their variables.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianBaseChangeMapFunctoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 4 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
