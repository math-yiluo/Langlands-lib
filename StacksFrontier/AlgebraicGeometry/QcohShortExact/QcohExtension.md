# Quasi-coherent sheaves are closed under extensions

Module `StacksFrontier.AlgebraicGeometry.QcohShortExact.QcohExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a short exact sequence of scheme module sheaves whose first term is quasi-coherent, evaluating the last map on any affine open is surjective (`surjective_app_of_shortExact`), by vanishing of higher Čech cohomology of the first term on standard covers. On a spectrum this combines with left exactness of global sections to preserve the short exact sequence in modules over the ring (`shortExact_map_moduleSpecΓFunctor`).

If both outer terms are quasi-coherent, the counit from the associated sheaf of global sections to the original sequence is an isomorphism at those terms, and the associated-sheaf functor is exact. By the five lemma the counit is an isomorphism at the middle term, proving `isQuasicoherent_X₂_of_shortExact_spec` (the extension assertion of Tag 01IE). `isQuasicoherent_X₂_of_shortExact` extends this to arbitrary schemes by exact restriction to affine opens and affine locality of quasi-coherence. The module docstring also announces the kernel and cokernel cases of two out of three, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IE](https://stacks.math.columbia.edu/tag/01IE) | `isQuasicoherent_X₂_of_shortExact_spec` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.4.17 | `isQuasicoherent_X₂_of_shortExact_spec` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohShortExact/QcohExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QcohExtension.isQuasicoherent_X₁_of_shortExact_spec`, `Stacks.AlgebraicGeometry.QcohExtension.isQuasicoherent_X₃_of_shortExact_spec`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
