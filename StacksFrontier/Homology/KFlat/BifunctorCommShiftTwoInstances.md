# Coherent shifts of a derived bifunctor

Module `StacksFrontier.Homology.KFlat.BifunctorCommShiftTwoInstances`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A ⥤ B ⥤ D` be a bifunctor of abelian categories, additive in each variable, with all total complexes defined. `homotopyBifunctor_commShift₂Int` equips the descent of `Tot F(-, -)` to the homotopy categories with `CommShift₂Int`: commutation isomorphisms with the integer shifts in each variable, natural, and commuting with each other up to the sign `(-1) ^ (p * q)`. `homotopyBifunctor_isTriangulated_obj` and `homotopyBifunctor_isTriangulated_flipObj` show that fixing one variable gives an exact functor, at the one-variable shift structures descended from this two-variable structure, not at unrelated shift data.

Assuming derived categories for `A`, `B` and `D`, and that the functors from the K-flat objects to the derived categories (`kFlatQLeft F`, `kFlatQ F`) are localizations at the quasi-isomorphisms, the same holds for the derived bifunctor: `derivedBifunctor_commShift₂Int`, `derivedBifunctor_isTriangulated_obj` and `derivedBifunctor_isTriangulated_flipObj`, through the corresponding instances for `kFlatToDerived F` on K-flat models.

Each structure is obtained by descending along a localization. The general lemmas behind the exactness statements are `Localization.isTriangulated_of_lifting` (two functors out of a localization lifting the same functor are exact together), `Localization.isTriangulated_objCommShift` (a bifunctor descended through two localizations is exact in one variable at the descended shift if it is so on the image of the first localization), with `Localization.natTrans_commShift_of_whiskerLeft`, `Localization.natTrans_commShift_objCommShift` and `Functor.CommShift.natTrans_commShift_ofConj` checking compatibility of the comparison isomorphisms with the shifts.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.7 | `homotopyBifunctor_isTriangulated_flipObj` | partial |
| SGA | 4½ Etat_0 1.3.3 | `homotopyBifunctor_isTriangulated_flipObj` | Exactness of P•(− |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorCommShiftTwoInstances.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
