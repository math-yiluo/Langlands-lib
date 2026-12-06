# Restriction of modules along a dense subsite

Module `StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.AffineSectionsFullyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let v : C ⥤ C′ be a functor exhibiting (C, J) as a dense subsite of (C′, K) in the sense of `IsDenseSubsite`, and let φ : S ⟶ `(v.sheafPushforwardContinuous RingCat J K).obj R` be a map of sheaves of rings. The module pushforward restricts along v and then restricts scalars along φ. The equality `Stacks.DenseSubsiteModules.pushforward_comp_toSheaf` identifies its underlying additive sheaf with the pushforward of the underlying additive sheaf.

The instance `Stacks.DenseSubsiteModules.faithful_pushforward` follows from faithfulness on additive sheaves for any φ. When φ is an isomorphism, `Stacks.DenseSubsiteModules.full_pushforward` extends each map of restricted modules as a map of additive sheaves and tests linearity on covers by subsite objects, where the scalars lift along φ. The ring and module universes need not coincide.

The module docstring announces that the affine-section functor of a big site over an affine base is fully faithful, together with the dense-subsite statement for the affine-spectrum functor and the bundled full faithfulness of the module pushforward; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/AffineSectionsFullyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
