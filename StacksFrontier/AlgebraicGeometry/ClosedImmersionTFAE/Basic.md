# Characterizations of closed immersions of schemes

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For i : Z → X, `IsQuotientOverAffineOpen` says that over an affine open U the pullback is a spectrum of a quotient of Γ(X, U), compatibly with its map to U ≅ Spec Γ(X, U). `closedImmersion_tfae` identifies six conditions: i is a closed immersion in Mathlib's sense; the quotient description holds on every affine open; it holds on an affine open cover; the underlying map is a closed embedding and the structure-sheaf map is epic as a map of modules; the preceding condition holds with quasi-coherent kernel ideal; and the underlying ringed-space map is a closed immersion in the library's sense `Stacks.ClosedImmersion.IsClosedImmersion`.

The first equivalence is affine-local. In the sheaf formulation, epimorphism makes the map locally surjective, hence surjective on stalks under the closed embedding. The kernel is quasi-coherent (`isQuasicoherent_idealSheaf`) by the imported results that the direct image of 𝒪_Z is quasi-coherent and that kernels of quasi-coherent modules are quasi-coherent; its local generators give the ringed-space condition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01QO](https://stacks.math.columbia.edu/tag/01QO) | `closedImmersion_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 4.2.2 | `closedImmersion_tfae` | (b) closed case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersionTFAE/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
