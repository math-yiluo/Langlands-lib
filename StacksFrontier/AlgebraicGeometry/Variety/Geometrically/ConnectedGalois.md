# Descending disconnectedness along a Galois extension

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedGalois`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K/k be Galois, possibly infinite, and let T → X be a morphism over k. If T_K is connected but X_K is disconnected, then X is disconnected (`not_connectedSpace_of_galois_baseChange`, Tag 038C).

The projection from X_K is both open and closed, by flat field extension and integrality. The pullback of T supplies the fibre-lifting condition for the image of the connected space T_K: if a fibre over X meets that image then it is contained in it. The topological lemma `connectedSpace_of_clopen_image` uses these facts to rule out a separation by clopen sets upstairs if X were connected. The stated result follows contrapositively.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [038C](https://stacks.math.columbia.edu/tag/038C) | `not_connectedSpace_of_galois_baseChange` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIA 2.1.2 | `connectedSpace_of_clopen_image` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedGalois.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
