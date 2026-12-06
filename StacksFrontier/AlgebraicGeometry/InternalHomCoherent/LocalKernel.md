# A local kernel presentation for internal Hom

Module `StacksFrontier.AlgebraicGeometry.InternalHomCoherent.LocalKernel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_locally_isoKernel_sheafInternalHom` is the first clause of Tag 01CQ: on a ringed space (Y, 𝒪), read as the ringed site `spaceRingedSite O` of its opens, if F is of finite presentation then for any module G every point has an open neighbourhood U on which the restriction of the internal Hom `sheafInternalHom` from F to G is isomorphic to the kernel of a map ∐_{i < m} G|_U ⟶ ∐_{j < n} G|_U. Everything is stated in one universe u.

`exists_isoKernel_sheafInternalHom` is the global case on any ringed site with sheafification: if F has a finite presentation P, the internal Hom from F to G is a kernel of a map between finite coproducts of copies of G. Internal Hom against G takes colimits in the first variable to limits, so it turns the cokernel of the presentation into a kernel (`presentationSheafInternalHomIso`); and internal Hom out of a finite free module is the corresponding finite coproduct of copies of G (`freeSheafInternalHomIso`), because internal Hom out of the structure sheaf is the identity (`unitInternalHomIso`, `unitSheafInternalHomIso`, from the uniqueness of right adjoints for the tensor–Hom adjunction). For the local statement, `exists_isFinite_presentation_of_mem` gives an open around the point on which F has a finite presentation, the global case is applied on the ringed site localized at that open, and `sheafInternalHomOverIso` (Tag 0E8H) identifies the restriction of the internal Hom with the internal Hom of the restrictions.

The coherence of the internal Hom (the second clause of Tag 01CQ) and its finite presentation, which the module docstring announces, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CQ](https://stacks.math.columbia.edu/tag/01CQ) | `exists_locally_isoKernel_sheafInternalHom` | local kernel presentation |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InternalHomCoherent/LocalKernel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 10 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.isCoherent_sheafInternalHom`, `Stacks.SheafOfModules.InternalHom.isCoherent_sheafInternalHom'`, `Stacks.SheafOfModules.InternalHom.isFinitePresentation_sheafInternalHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
