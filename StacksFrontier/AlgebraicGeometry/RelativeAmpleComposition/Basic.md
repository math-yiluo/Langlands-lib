# Restricting an ample module to a quasi-compact open

Module `StacksFrontier.AlgebraicGeometry.RelativeAmpleComposition.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For nested opens W⊆Z of a scheme, `restrictLeIso` compares restriction of a module from the ambient scheme to W with restriction first to Z and then to W. If the restriction of an invertible module to Z is ample and W is quasi-compact, `isAmple_restrict_of_le` gives ampleness on W, using pullback along the open immersion.

The inverse image of a compact open under a quasi-compact morphism is quasi-compact (`compactSpace_preimage_of_isCompact`). Consequently `isAmple_preimage_of_le_preimage` gives ampleness over the inverse image of a quasi-compact open `V ⊆ g⁻¹(U)` of the intermediate scheme (where `g : Y → S`), assuming ampleness over the inverse image of U under the composite. `RelativeAmpleLocalOnBase` defines the sufficient criterion of relative ampleness from ample restrictions above affine neighbourhoods with a quasi-compact morphism; that criterion is only named here. Its docstring calls it unproved, but it is proved as `Stacks.RelativeAmpleLocalOnBase.relativeAmpleLocalOnBase` in `StacksFrontier.AlgebraicGeometry.RelativeAmple.LocalOnBase`.

The module docstring also announces Tag 0C4L when every affine open of Y maps into an affine open of S or S is affine, and Tag 0C4K over an affine base; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmpleComposition/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.RelativeAmpleComposition.exists_threshold_isRelativelyAmple_comp_of_isAffine`, `Stacks.RelativeAmpleComposition.isRelativelyAmple_of_comp_of_forall_exists_affine`, `Stacks.RelativeAmpleComposition.isRelativelyAmple_of_comp_of_isAffine`, `Stacks.RelativeAmpleComposition.isRelativelyAmple_tensorPullbackPowModule_of_isAffine_base`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
