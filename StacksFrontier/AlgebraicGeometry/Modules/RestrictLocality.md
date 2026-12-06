# Finite type and quasi-coherence on open covers

Module `StacksFrontier.AlgebraicGeometry.Modules.RestrictLocality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isFiniteType_restrict` proves that restriction of a finite-type module along an open immersion remains of finite type, since restriction is isomorphic to pullback. `generatingSectionsRestrictImage` transports generating sections on an open of an open subscheme to the corresponding open image in the ambient scheme, with unchanged generator index. It uses composition of restrictions and the open-image isomorphism.

`isFiniteType_of_iSup_eq_top` proves finite type from finite type on any open cover: take local generating families on refinements of the covering opens and transport them to the ambient opens. `isQuasicoherent_of_iSup_eq_top` is the analogous open-cover criterion for quasi-coherence, via local presentations. `isFiniteType_restrict_top_iff` gives invariance under restriction to the whole scheme viewed as an open subscheme, by restricting back along the inverse of the canonical isomorphism (`restrictTopRestrictIso`) and transporting finite type.

The comparison of restriction functors for nested opens, the finiteness of sections on affine opens, the locality of finite type through affine charts and the two-open case, which the module docstring announces, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/RestrictLocality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 8 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
