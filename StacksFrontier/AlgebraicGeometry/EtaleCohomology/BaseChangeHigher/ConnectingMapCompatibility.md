# Compatibility of derived comparison maps with shifts

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a natural transformation τ of additive functors between preadditive categories, `natTransCommShift_mapHomologicalComplex` and `natTransCommShift_mapHomotopyCategory` show that τ applied degreewise to ℤ-indexed cochain complexes, and to their homotopy category, commutes with the shift; for abelian categories `natTransCommShift_mapPlus` gives the same on the bounded-below homotopy category. The complex case is degreewise; the homotopy case follows by whiskering with the quotient functor, which is surjective on objects, and the bounded-below case by lifting through the full subcategory. For an isomorphism e : F ⋙ G ≅ H of additive functors, `natTransCommShift_mapHomologicalComplexCompIso`, `natTransCommShift_mapHomotopyCategoryCompIso` and `natTransCommShift_mapHomotopyCategoryPlusCompIso` give the same property for the induced comparison isomorphisms, using the two-step comparison `mapHomotopyCategoryCompFactors`.

For a square τ : F ⋙ G ⟶ G' ⋙ F' of additive functors between abelian categories with enough injectives, `natTransCommShift_onHomotopy` shows that the imported comparison `onHomotopy` on bounded-below homotopy categories commutes with the shift provided four ingredients do: the comparison e for RG, the degreewise transformation of τ, and the two composition isomorphisms. `natTransCommShift_derived` passes shift compatibility from `onHomotopy` to its descent `derived` along the derived-functor unit, by the universal property of the right derived functor RF ⋙ RG. No exactness is assumed; the shift structures on the bounded-below right derived functors and the standard derived-category model are local instances.

The connecting morphisms and their compatibility with the base change map of Tag 0F02 that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/ConnectingMapCompatibility.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 13 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.BaseChange.comm_of_conjugate`, `Stacks.Cohomology.BaseChange.singleTrianglePlus`, `Stacks.EtaleCohomology.commShift_smallEtaleDerivedBaseChangeAb`, `Stacks.EtaleCohomology.derivedBaseChangeSource`, `Stacks.EtaleCohomology.derivedBaseChangeTarget`, `Stacks.EtaleCohomology.higherBaseChangeMapAb_comm`, `Stacks.EtaleCohomology.higherBaseChangeMapAb_comm'`, `Stacks.EtaleCohomology.higherBaseChangeδSource`, `Stacks.EtaleCohomology.higherBaseChangeδTarget`, `Stacks.EtaleCohomology.natTransCommShift_smallEtaleDerivedBaseChangeAb`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
