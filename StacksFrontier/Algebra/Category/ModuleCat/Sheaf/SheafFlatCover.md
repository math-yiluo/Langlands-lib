# Colimits of sheaves of modules under tensoring

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafFlatCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on a site with topology J. For fixed F, tensoring sheaves of O-modules with F on the right preserves colimits in the first variable.

## Main definitions and results

`moduleSheafification` sheafifies modules over the underlying sheaf of rings. `ringSheafCompare` is the identity on the underlying ring presheaf, viewed as the comparison used by this construction; it is locally injective and locally surjective. The counit gives `forgetCompModuleSheafificationIso`: sheafifying the underlying presheaf of a sheaf gives it back.

The presheaf endofunctor `tensorRightOf` (`tensorRight` with both module universes `max t w`) preserves colimits of size `max t w` by the sectionwise tensor result (`preservesColimitsOfSize_tensorRightOf`). The separate construction `tensorRightNatTrans` sends a map N ⟶ N′ of presheaves of modules to a natural transformation from tensoring with N to tensoring with N′, verified on pure tensors.

`isColimitSheafTensorRightMapCocone` maps a colimit cocone of sheaves to a colimit cocone after tensoring with F. It assumes presheaf colimits of that diagram shape exist and are preserved by tensoring with the underlying presheaf of F. Two general lemmas carry the argument: for a functor G preserving colimits of the shape of a colimit cocone s, `isIso_map_desc` shows that G inverts the comparison map from s to a cocone t when G maps t to a colimit cocone, and `isColimitMapCocone` gives the converse. The comparison from the colimit of the underlying presheaves to the underlying presheaf of the colimit sheaf becomes invertible after sheafification, so it is locally bijective. Tensoring and then sheafifying inverts this comparison, which lets the presheaf colimit calculation prove the sheaf result. The instances `preservesColimitsOfSize_sheafTensorRight` and `preservesFiniteColimits_sheafTensorRight` give the resulting colimit-preservation properties.

## Watch for

The sheaf result is at module universe `max t w` for ring universe `w`. It assumes that forgetting commutativity preserves the sheaf condition, and that weak sheafification of abelian groups in that universe exists and inverts exactly the locally bijective maps. The module docstring also announces flat covers and preservation of a short exact sequence with flat quotient (Tags 03EW and 03EX); neither assertion is proved here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `isColimitSheafTensorRightMapCocone` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafFlatCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 15 are kept. The 41 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
