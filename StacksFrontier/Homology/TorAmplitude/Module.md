# Flat resolutions and module Tor dimension

Module `StacksFrontier.Homology.TorAmplitude.Module`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring `R`, `hasTorDimensionLE_iff_hasFlatRepresentative` identifies, for a natural number `d`, Tor dimension at most `d` of `M` with having a flat cochain representative of `M[0]` concentrated in `[−d, 0]`. It also identifies Tor amplitude `[0, 0]` of `M[0]` with flatness of `M`. The derived tensor bifunctor is supplied with comparison maps and left derived universal properties for tensoring with each module in degree zero; modules are in the universe of `R`.

Use the flat representative criterion; for `[0, 0]`, `hasFlatRepresentative_single_zero_iff` identifies the unique possible nonzero term with `M` by full faithfulness of the degree-zero embedding. Conversely, the one-term complex on a flat module is such a representative. `hasFlatRepresentative_single_zero_iff` itself is stated for modules in `ModuleCat.{max u v} R`, with `u` the universe of `R`. Both results use the standard model of the derived category.

The file names Tag 066F.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.9 | `hasTorDimensionLE_iff_hasFlatRepresentative` | (i) ⇔ (iii) for K = M[0] |
| SGA | 6 I 5.4 | `hasTorDimensionLE_iff_hasFlatRepresentative` | For all d, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/Module.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
