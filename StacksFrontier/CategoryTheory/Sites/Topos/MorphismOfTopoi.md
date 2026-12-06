# Morphisms of topoi as adjoint pairs

Module `StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structure `MorphismOfTopoi` specifies a direct image E→F, an inverse image F→E left adjoint to it, and preservation of finite limits by the inverse image. It is stated for arbitrary categories, so it can be applied to sheaf categories without additional axioms in the structure itself. Note the direction: a morphism Sh(D)→Sh(C) is a `MorphismOfTopoi (Sheaf K A) (Sheaf J A)`. The module docstring also announces the identity, composition, a lemma on transposing along a composite adjunction, and the morphism of topoi induced by a morphism of sites, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Topos/MorphismOfTopoi.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 7 are kept. The 7 left out are not needed by the results for which the extract is made: `Adjunction.comp_homEquiv_apply`, `CategoryTheory.Functor.IsMorphismOfSites.morphismOfTopoi`, `MorphismOfTopoi.comp`, `MorphismOfTopoi.comp_adj`, `MorphismOfTopoi.comp_inverseImage`, `MorphismOfTopoi.comp_pushforward`, `MorphismOfTopoi.id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
