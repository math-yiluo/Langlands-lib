# Shrinking around a singleton fibre of a finite morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.FiniteSingletonFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be finite and suppose the set-theoretic fibre over y is the singleton {x}. For any open neighborhood U of x, `AlgebraicGeometry.exists_open_preimage_le` gives an open V containing y with f⁻¹(V) ⊆ U. Finite morphisms are closed, so the complement of the image of X ∖ U is an open neighborhood of y whose preimage is contained in U. No assertion of scheme-theoretic equality of the fibre with a point is needed.

The module docstring also announces results on the stalk map at x and on stalks of pushforwards of quasi-coherent modules; the file contains none of these.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05B8](https://stacks.math.columbia.edu/tag/05B8) | `exists_open_preimage_le` | inverse_image_neighbourhoods |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/FiniteSingletonFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
