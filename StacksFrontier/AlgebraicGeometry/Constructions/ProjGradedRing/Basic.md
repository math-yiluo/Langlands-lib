# Quasi-coherence of associated graded-module sheaves

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjGradedRing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring `S` and a compatibly integer-graded `S`-module `M` with an internal direct-sum decomposition, `associatedModuleSheaf_isQuasicoherent` gives quasi-coherence of the sheaf of degree-zero local homogeneous fractions on `Proj S`. The sections of the ring and module sheaves are taken in the same universe here; the variant for independent universes announced by the module docstring is not in the file.

The proof uses the standard affine cover by `D₊(f)` for positive-degree homogeneous `f`. On such a chart it identifies sections with `M₍f₎` and shows that restriction to principal opens localizes this module, using compatibility of the standard-open section isomorphisms with the degree-zero restriction map. The affine localization criterion supplies a presentation, which is transported to the slice over the chart. The cover and its presentations give quasi-coherence. The scheme structure and affine chart identifications are inputs to this result, not new constructions here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MB](https://stacks.math.columbia.edu/tag/01MB) | `associatedModuleSheaf_isQuasicoherent` | associated graded-module sheaves are quasi-coherent |
| [01MB](https://stacks.math.columbia.edu/tag/01MB) | `AlgebraicGeometry.Proj` | the projective spectrum is a scheme |
| [01MB](https://stacks.math.columbia.edu/tag/01MB) | `AlgebraicGeometry.Proj.basicOpenIsoSpec` | canonical standard-open identification |
| [01MB](https://stacks.math.columbia.edu/tag/01MB) | `AlgebraicGeometry.Proj.isAffineOpen_basicOpen` | standard opens are affine |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.2.1 | `associatedModuleSheaf_isQuasicoherent` | affine base |
| EGA | II 3.2.2 | `associatedModuleSheaf_isQuasicoherent` | affine base Y |
| EGA | II 2.4.1 | `AlgebraicGeometry.Proj` | (f) |
| EGA | II 3.1.1 | `AlgebraicGeometry.Proj` |  |
| EGA | II 3.1.3 | `AlgebraicGeometry.Proj` | special case |
| EGA | II 7.4.14 | `AlgebraicGeometry.Proj` | more general |
| EGA | II 8.3.1 | `AlgebraicGeometry.Proj` | special case |
| EGA | III 3.3.1 | `AlgebraicGeometry.Proj` | special case |
| EGA | III 4.3.13 | `AlgebraicGeometry.Proj` |  |
| EGA | IV 18.12.17 | `AlgebraicGeometry.Proj` |  |
| SGA | 6 VI 2.3.2 | `AlgebraicGeometry.Proj.basicOpenIsoSpec` | (f), special case |
| EGA | II 2.3.5 | `AlgebraicGeometry.Proj.basicOpenIsoSpec` |  |
| EGA | II 2.3.6 | `AlgebraicGeometry.Proj.basicOpenIsoSpec` | more general |
| EGA | II 2.4.1 | `AlgebraicGeometry.Proj.basicOpenIsoSpec` |  |
| EGA | II 3.1.4 | `AlgebraicGeometry.Proj.basicOpenIsoSpec` | special case |
| EGA | II 7.4.14 | `AlgebraicGeometry.Proj.basicOpenIsoSpec` | partial |
| SGA | 6 VI 2.3.2 | `AlgebraicGeometry.Proj.isAffineOpen_basicOpen` | affineness of D₊(f) |
| EGA | II 2.4.1 | `AlgebraicGeometry.Proj.isAffineOpen_basicOpen` | (f) |
| EGA | II 3.1.4 | `AlgebraicGeometry.Proj.isAffineOpen_basicOpen` | affineness of X_f over Y |
| EGA | II 5.5.7 | `AlgebraicGeometry.Proj.isAffineOpen_basicOpen` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjGradedRing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.associatedModuleSheafULift_isQuasicoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 20 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
