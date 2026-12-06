# Induction over quasi-compact open immersions

Module `StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedBaseChangeGlobal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Y` be a quasi-compact quasi-separated scheme, and let a property be assigned to a scheme together with a morphism to `Y`. Suppose it holds for affine open immersions into `Y`, and for a quasi-compact quasi-separated open immersion `Z ⟶ Y` follows from the property for two opens covering `Z` and their intersection, with the induced morphisms to `Y`. Then it holds for the identity of `Y`.

`compact_open_immersion_induction_on` restates compact-open induction ([Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)) by quantifying over quasi-compact quasi-separated schemes with a specified open immersion onto the given open. For the induction step, pull the two opens back to `Z`; they cover all of `Z`, and their intersection remains quasi-compact by quasi-separatedness. In the affine case, `Z` is affine because the open immersion identifies it with an affine open of `Y`. The module docstring also announces the localization step and the cover step of Tag 0DJ9 for the derived base-change map; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 1 are kept. The 34 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
