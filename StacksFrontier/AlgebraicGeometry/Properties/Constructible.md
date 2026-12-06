# Local constructibility on affine opens

Module `StacksFrontier.AlgebraicGeometry.Properties.Constructible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLocallyConstructible_iff_forall_affineOpens` says that a subset of a scheme is locally constructible exactly when its intersection with each affine open is constructible in that open. The affine opens cover the scheme, and local constructibility can be checked on that cover. On an affine open, local constructibility is equivalent to constructibility by quasi-compactness and quasi-separatedness in the prespectral topology. `spectralSpace_affineOpen` records the spectral-space structure of an affine open.

The module docstring also announces the behaviour of locally constructible sets near generic points of irreducible components and the spectrality of quasi-compact quasi-separated schemes, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [054C](https://stacks.math.columbia.edu/tag/054C) | `isLocallyConstructible_iff_forall_affineOpens` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 3.7 | `isLocallyConstructible_iff_forall_affineOpens` | (iii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Constructible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.compl_mem_nhds_of_isLocallyConstructible_of_mem_genericPoints`, `AlgebraicGeometry.eq_of_specializes_genericPoint`, `AlgebraicGeometry.mem_nhds_of_isLocallyConstructible_of_mem_genericPoints`, `AlgebraicGeometry.spectralSpace_of_compactSpace_of_quasiSeparatedSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
