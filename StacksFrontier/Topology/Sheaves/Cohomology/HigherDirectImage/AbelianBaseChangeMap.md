# Descending a mate to bounded below derived categories

Module `StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianBaseChangeMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F : A ⥤ B, G : B ⥤ D, G' : A ⥤ C and F' : C ⥤ D be functors. Given adjunctions G ⊣ P and G' ⊣ P' and an isomorphism `e : P' ⋙ F ≅ F' ⋙ P`, `mate` is the transformation `F ⋙ G ⟶ G' ⋙ F'` built from the unit of G' ⊣ P', the isomorphism e and the counit of G ⊣ P.

For abelian A, B, C, D with enough injectives in A, B and C and additive F, F', G, G', a transformation `τ : F ⋙ G ⟶ G' ⋙ F'` and an isomorphism `e` between `G.mapHomotopyCategoryPlus ⋙ Qh` and `Qh ⋙ RG` (degreewise G against RG on K⁺(B)), the file defines:

- `mapPlus τ`, τ applied degreewise on bounded below homotopy categories;
- `onHomotopy`, the map RG(Q(F K)) ⟶ RF'(RG'(Q K)) for K in K⁺(A), obtained from e⁻¹, τ degreewise and the derived-functor units of RF' and RG';
- `derived`, a transformation `RF ⋙ RG ⟶ RG' ⋙ RF'` of functors D⁺(A) ⥤ D⁺(D).

`derived` is `rightDerivedDesc` of `onHomotopy`: RF ⋙ RG is a right derived functor of K⁺(F) ⋙ Qh ⋙ RG, with the unit of RF followed by RG, because that unit is invertible on bounded below complexes of injectives. `derived_fac` states that `derived`, composed with this unit, is `onHomotopy`, which determines `derived`.

`exactUnit_isIso`, made an instance, proves that the right-derived-functor unit of an additive functor F : A ⥤ B preserving finite limits and finite colimits, with A abelian with enough injectives, is an isomorphism: such F preserves quasi-isomorphisms. For an exact G it gives the isomorphism e, which the file does not build. The instances `abelianInverseImage_additive` and `abelianInverseImage_preservesFiniteLimits` show that inverse image of abelian sheaves along a continuous map of spaces in `TopCat.{u}`, with groups in `AddCommGrpCat.{u}`, is additive and preserves finite limits.

The module docstring announces the inverse image on D⁺, the base change map g⁻¹Rf_* ⟶ Rf'_*(g')⁻¹ of abelian sheaves and its characterization (Tags 02N7 and 09V6); none of these is in the file, which holds only the general recipe and the exactness of inverse image.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.2.13 | `onHomotopy` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianBaseChangeMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 8 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
