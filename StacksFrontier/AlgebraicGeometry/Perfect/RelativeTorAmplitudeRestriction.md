# Open restriction of pseudo-coherent complexes

Module `StacksFrontier.AlgebraicGeometry.Perfect.RelativeTorAmplitudeRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space, `isPseudoCoherentComplex_restrictComplex` shows that restriction to an open preserves pseudo-coherence of a cochain complex by restricting its approximation in each degree. Given a pseudo-coherent representative of a derived object, its restriction represents the derived restriction, so `isPseudoCoherent_derivedRestrictModules` gives pseudo-coherence there as well. Here pseudo-coherence is the unbounded notion: one representative that is `m`-pseudo-coherent for every `m`. The module docstring also announces results on shifting and on Tor amplitude over the base, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 2 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
