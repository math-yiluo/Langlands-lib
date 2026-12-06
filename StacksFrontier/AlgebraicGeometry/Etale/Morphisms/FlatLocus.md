# Openness of the relative flat locus

Module `StacksFrontier.AlgebraicGeometry.Etale.Morphisms.FlatLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → Y locally of finite type, Y locally Noetherian, and F a coherent 𝒪_X-module, `AlgebraicGeometry.isOpen_setOf_coherent_flatOverAt` states that the set of x where F_x is flat over 𝒪_{Y,f(x)} is open. The source is locally Noetherian, so coherence gives quasi-coherence and finite presentation. The relative flat-locus theorem for quasi-coherent modules of finite presentation then applies.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.1.1 | `isOpen_setOf_coherent_flatOverAt` |  |
| SGA | 1 IV 6.10 | `isOpen_setOf_coherent_flatOverAt` |  |
| EGA | IV 11.1.6 | `isOpen_setOf_coherent_flatOverAt` | case C = B |
| EGA | IV 11.3.1 | `isOpen_setOf_coherent_flatOverAt` | Noetherian case |
| SGA | 3 VIB 13.1 | `isOpen_setOf_coherent_flatOverAt` | (i) U open |
| SGA | 3 VIB 2.5 | `isOpen_setOf_coherent_flatOverAt` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Etale/Morphisms/FlatLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
