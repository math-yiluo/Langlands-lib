# Specialized naturality for the K-injective Hom comparison

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomAdditive`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)`, the natural comparison `derivedSheafHomComparison` of derived internal Hom with the ordinary internal Hom complex into a K-injective target is read one variable at a time. `derivedSheafHomComparison_naturality_id_source`: for a complex `A` and a morphism `φ : B ⟶ B'` of K-injective complexes, the comparison intertwines the map induced by `Q(φ)` on `RHom(QA, −)` with the class of `homMap X (𝟙 A) φ`. `derivedSheafHomComparison_naturality_id_target`: for a K-injective complex `E` and `φ : A' ⟶ A`, it intertwines precomposition with `Q(φ)` with the class of `homMap X φ (𝟙 E)`. Both are obtained from the general naturality statement `derivedSheafHomComparison_naturality` by simplifying the identity map in the other variable.

The module docstring announces that derived internal Hom is additive and linear over the structure sheaf; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomAdditive.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 2 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
