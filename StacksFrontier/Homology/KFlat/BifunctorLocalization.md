# Deriving an additive bifunctor by K-flat localization

Module `StacksFrontier.Homology.KFlat.BifunctorLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive bifunctor `F : A ⥤ B ⥤ D` between abelian categories whose total complexes exist, K-flatness is an object property of its homotopy categories: `kFlatObjects` on `K(B)`, and `kFlatObjectsLeft` on `K(A)` for the mirror predicate `KFlatLeft` (`Tot(F(K, G))` acyclic for every acyclic `G`). On either side it is the intersection of the preimages of the acyclic objects under totalization against fixed acyclic complexes in the opposite slot (`kFlatObjects_iff`, `kFlatObjectsLeft_iff`). This gives triangulated full subcategories (`kFlatObjects_isTriangulated`, `kFlatObjectsLeft_isTriangulated`). `kFlatLeft_iff_kFlat_flip` identifies `KFlatLeft F` with `KFlat F.flip`.

If the indicated K-flat resolutions exist, the inclusions of these subcategories induce localizations at their quasi-isomorphisms (`kFlatQ_isLocalization`, `kFlatQLeft_isLocalization`, and the instance forms under `HasLeftResolutions`). Totalization already descends to homotopy categories (`homotopyBifunctor`), and it inverts a quasi-isomorphism in either slot when the opposite factor is K-flat (`quasiIso_of_kFlatLeft`, `kFlatToDerived_inverts`). Thus `derivedBifunctor` descends to the two derived categories, given the two localization instances, and `comparison` identifies it with ordinary totalization on a left K-flat `K` and a K-flat `L`. The fractions results also show that derived arrows can be represented up to isomorphism by arrows between K-flat models (`kFlatQ_mapArrow_essSurj`, `kFlatQLeft_mapArrow_essSurj`).

The module docstring also lists, among its main results, the forms of the localized-equivalence statements taking the resolutions as an explicit hypothesis; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 1.3.3 | `homotopyBifunctor` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 77 declarations of the source file 53 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
