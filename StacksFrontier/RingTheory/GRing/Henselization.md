# Regularity of completion maps of G-rings

Module `StacksFrontier.RingTheory.GRing.Henselization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `isRegularRingHom_algebraMap_adicCompletion`: if `A` is a G-ring (`StacksIsGRing`) and `I` is any ideal of `A`, the canonical map `A → Â` to the `I`-adic completion is a regular ring homomorphism. Regularity is tested on local rings: for a prime `q` of `Â` over `p`, the map `A_p → Â_q` is flat and induces an isomorphism of completions, so `A_p → (Â_q)^` is regular by the G-ring hypothesis; since `Â_q → (Â_q)^` is faithfully flat, regularity descends to `A_p → Â_q`.
- `isRegularRingHom_algebraMap_of_geometricallyRegular_fibers`: a flat algebra `A → B` whose fibres over all primes `p` are geometrically regular over `κ(p)` is a regular ring homomorphism.
- `Stacks.GRing.formalFibersHaveAt_iff_isRegularRingHom`: for a Noetherian local ring `A`, the formal fibres of `A` are geometrically regular (`FormalFibersHaveAt` for geometric regularity) if and only if `A → Â` is regular.

The module docstring also announces the check at maximal ideals, regularity of localization maps and the permanence of G-rings under henselization and strict henselization (Tags 07PT, 0AH3, 07QR); none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AH2](https://stacks.math.columbia.edu/tag/0AH2) | `isRegularRingHom_algebraMap_adicCompletion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GRing/Henselization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 3 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
