# Local tests, composition and descent of regular ring maps

Module `StacksFrontier.RingTheory.Regular.RegularRingHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A ring map `f : R → S` is regular (`IsRegularRingHom f`) when it is flat and every fibre `p.Fiber S` at a prime `p` of `R` is Noetherian and geometrically regular over `κ(p)`. `isRegularRingHom_algebraMap_iff` and `isRegularRingHom_iff_of_eq_algebraMap` restate this for an algebra structure, and `IsRegularRingHom.comp_ringEquiv` composes a regular map with a ring isomorphism. Supporting lemmas show that a geometrically regular algebra over a field is Noetherian (`Algebra.StacksIsGeometricallyRegular.isNoetherianRing`) and that geometric regularity passes to localizations and along algebra isomorphisms (`Algebra.StacksIsGeometricallyRegular.of_isLocalization`, `Algebra.StacksIsGeometricallyRegular.of_algEquiv`).

For a Noetherian target, `isRegularRingHom_tfae_localizations` characterizes regularity by the induced maps from source local rings to target local rings, either at every target prime or just at every target maximal ideal. `isRegularRingHom_comp`: a composite of regular maps is regular provided the composite fibres are Noetherian; the proof compares fibre local rings, using flat ascent of regularity. `isRegularRingHom_of_comp_of_flat_of_surjectiveOnSpec`: if `g ∘ f` is regular and `g` is flat and surjective on spectra, then `f` is regular, by faithfully flat descent on the fibres.

The module docstring also announces stability under finite type base change, the cases of filtered colimits of smooth algebras and of field extensions, and transport along ring isomorphisms of base and algebra; those results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07BZ](https://stacks.math.columbia.edu/tag/07BZ) | `IsRegularRingHom` |  |
| [07C0](https://stacks.math.columbia.edu/tag/07C0) | `isRegularRingHom_tfae_localizations` |  |
| [07QI](https://stacks.math.columbia.edu/tag/07QI) | `isRegularRingHom_comp` |  |
| [07NT](https://stacks.math.columbia.edu/tag/07NT) | `isRegularRingHom_of_comp_of_flat_of_surjectiveOnSpec` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Regular/RegularRingHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 30 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsGeometricallyRegular.isNoetherianRing` is `Algebra.StacksIsGeometricallyRegular.isNoetherianRing` here; `Algebra.IsGeometricallyRegular.of_algEquiv` is `Algebra.StacksIsGeometricallyRegular.of_algEquiv` here; `Algebra.IsGeometricallyRegular.of_isLocalization` is `Algebra.StacksIsGeometricallyRegular.of_isLocalization` here.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
