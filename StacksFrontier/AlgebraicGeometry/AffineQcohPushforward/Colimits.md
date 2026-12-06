# Locality and colimits of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

In `Stacks.AlgebraicGeometry.QuasicoherentColimits`, `isQuasicoherent_of_restrict_affineOpens` proves that a module is quasi-coherent if its restrictions to all affine opens are. The affine opens supply a cover, and quasi-coherence on each gives a presentation there.

For a diagram of quasi-coherent modules on Spec R indexed by K, `isQuasicoherent_of_isColimit_spec` shows that the vertex of a colimit cocone in the category of all modules on Spec R is quasi-coherent. It assumes K-shaped colimits in R-modules and represents the diagram by the tilde of an R-module diagram. The tilde functor preserves its colimit. The theorem `isQuasicoherent_of_isColimit_of_isoSpec` transports the result to a scheme isomorphic to a spectrum.

On any scheme, `isQuasicoherent_of_isColimit` uses that restriction to an affine open preserves colimits and quasi-coherence, then applies the affine-open criterion. It assumes K-shaped colimits in R-modules for every commutative ring R in the scheme universe. The same result is packaged as closure of the object property under K-shaped colimits (`isClosedUnderColimitsOfShape`) and as `isQuasicoherent_colimit` for a diagram with an existing colimit. The instances `isQuasicoherent_cokernel` and `isQuasicoherent_sigma` specialize to cokernels and to coproducts indexed by a type in the scheme universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ID](https://stacks.math.columbia.edu/tag/01ID) | `isQuasicoherent_of_isColimit_spec` | colimits |
| [01ID](https://stacks.math.columbia.edu/tag/01ID) | `isQuasicoherent_sigma` | direct sums |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineQcohPushforward/Colimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
