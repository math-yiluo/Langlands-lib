# Connected components after extending a separably closed field

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme over a separably closed field k, base change to an arbitrary field extension induces, through the first projection X_{k'} → X, a bijection on connected components (`baseChange_connectedComponents_bijective`, Tag 0363). The spectrum map of the extension is geometrically connected by the algebraic criterion over k. Its base change to the scheme is open and geometrically connected and induces the stated comparison of connected components. In particular, over k ordinary connectedness is equivalent to geometric connectedness (`geometricallyConnected_iff_connectedSpace`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0363](https://stacks.math.columbia.edu/tag/0363) | `baseChange_connectedComponents_bijective` | bijection on connected components |
| [0363](https://stacks.math.columbia.edu/tag/0363) | `geometricallyConnected_iff_connectedSpace` | geometric connectedness |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.3.4 | `baseChange_connectedComponents_bijective` | special case |
| EGA | IV 4.4.1 | `baseChange_connectedComponents_bijective` | special case |
| EGA | IV 4.5.15 | `baseChange_connectedComponents_bijective` | special case |
| EGA | IV 4.5.21 | `baseChange_connectedComponents_bijective` | more general |
| EGA | IV 4.5.6 | `baseChange_connectedComponents_bijective` | (i), special case |
| SGA | 3 VIA 4.1 | `baseChange_connectedComponents_bijective` | special case |
| EGA | IV 4.4.4 | `geometricallyConnected_iff_connectedSpace` | more general |
| EGA | IV 8.4.5 | `geometricallyConnected_iff_connectedSpace` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedSeparablyClosed.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
