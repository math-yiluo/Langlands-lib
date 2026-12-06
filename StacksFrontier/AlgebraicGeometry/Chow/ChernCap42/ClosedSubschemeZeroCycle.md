# Scheme-theoretic intersection as inverse image along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Chow.ChernCap42.ClosedSubschemeZeroCycle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let T, D be ideal-sheaf data on a scheme Y, and let `g : Z ⟶ Y` be a closed immersion presenting the closed subscheme defined by T, via an isomorphism `e` from that subscheme to Z over Y. `exists_iso_comap_sup` identifies the closed subscheme of Z defined by the inverse image `D.comap g` with the closed subscheme of Y defined by `T ⊔ D`, compatibly with the maps to Y. This supremum is of ideals, so it describes the intersection, not the union, of the closed subschemes.

The two ideal inclusions give maps from the intersection to the two subschemes and hence to the pullback. Conversely, the map from the inverse image to Y kills both ideals, so factors through their supremum. Cancellation of the closed immersions shows the maps are inverse.

This is the only result of the file. The module docstring describes the proof of Tag 02SQ (the cap product of the first Chern class with a closed subscheme) and the definitions and results leading to it; none of them is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 4.4.3 | `exists_iso_comap_sup` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/ClosedSubschemeZeroCycle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 1 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
