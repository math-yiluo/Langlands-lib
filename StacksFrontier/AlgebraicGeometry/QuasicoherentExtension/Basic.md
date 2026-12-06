# Quasi-coherent sheaves in short exact sequences on affine schemes

Module `StacksFrontier.AlgebraicGeometry.QuasicoherentExtension.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a short exact sequence of module sheaves on an affine scheme, `isQuasicoherent_left_of_shortExact` proves that the left term is quasi-coherent if the middle and right terms are, since it is a kernel. The theorem `isQuasicoherent_middle_of_shortExact` proves the extension direction: if both outer terms are quasi-coherent then the middle term is quasi-coherent.

For the latter argument, the sequence is moved to `Spec Γ(X)` along `X.isoSpec`. There affine acyclicity makes global sections exact on the sequence, and the associated-sheaf functor reconstructs it; the comparison with the original sequence is invertible on the outer terms and therefore on the middle term. The module docstring also announces the case of the right term, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01IE](https://stacks.math.columbia.edu/tag/01IE) | `isQuasicoherent_left_of_shortExact` | left term |
| [01IE](https://stacks.math.columbia.edu/tag/01IE) | `isQuasicoherent_middle_of_shortExact` | middle term |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasicoherentExtension/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.QuasicoherentExtension.isQuasicoherent_right_of_shortExact`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
