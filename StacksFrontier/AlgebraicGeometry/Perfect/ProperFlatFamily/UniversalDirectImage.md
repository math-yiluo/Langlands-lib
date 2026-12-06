# Structure-sheaf comparison as a ring or module isomorphism

Module `StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UniversalDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are in the namespace `Stacks.AlgebraicGeometry.ProperFlatFamilyUnit`. For a morphism of ringed sites, given by a continuous functor `F` and a morphism of sheaves of rings `φ : S ⟶ F_* R`, `isIso_unitToPushforwardObjUnit_iff` states that the canonical map `𝒪 ⟶ f_* 𝒪` of sheaves of modules (`SheafOfModules.unitToPushforwardObjUnit φ`) is an isomorphism exactly when `φ` is bijective on sections over every object. Forgetting to presheaves of abelian groups reflects isomorphisms and reduces this assertion to the objectwise test.

For a morphism of schemes `f : X ⟶ Y`, `isIso_c_iff_isIso_app` and `isIso_c_iff` test invertibility of the structure-sheaf map `f.c : 𝒪_Y ⟶ f_* 𝒪_X` by isomorphism, respectively bijectivity, of `f.app U` for every open `U` of `Y`. `isIso_c_iff_isIso_unitToPushforwardObjUnit` identifies this with invertibility of the module comparison for `f.toRingCatSheafHom`, by combining the two. The identifications need no properness, flatness or finite presentation. The module docstring also announces results on fibres and base changes for Tag 0E62, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatFamily/UniversalDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 4 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
