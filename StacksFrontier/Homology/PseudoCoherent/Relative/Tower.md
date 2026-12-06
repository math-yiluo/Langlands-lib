# The derived extension-of-scalars functor

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Tower`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `derivedExtensionScalars` names the functor from D(A) to D(B) obtained by deriving extension of scalars along a finite-type map A → B of commutative rings, with rings and modules in one universe. The declaration takes the relative pseudo-coherence of B as a B-module over A as an argument, but does not use it: its value is the functor of the general derived scalar extension construction along `algebraMap A B`.

The module docstring announces that this functor preserves relative m-pseudo-coherence and relative pseudo-coherence over a base R along a tower R → A → B; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Tower.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 1 are kept. The 43 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 14 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
