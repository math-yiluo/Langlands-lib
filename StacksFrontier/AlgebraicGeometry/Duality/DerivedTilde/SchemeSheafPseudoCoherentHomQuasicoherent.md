# Quasi-coherence of derived internal Hom

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.SchemeSheafPseudoCoherentHomQuasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme Y, E pseudo-coherent in D(𝒪_Y), and F bounded below with quasi-coherent cohomology, `AlgebraicGeometry.derivedCategoryB_derivedSheafHom_of_isPseudoCoherent` proves that Rℋom_{𝒪_Y}(E,F) has quasi-coherent cohomology. The derived categories are those of the model `HasDerivedCategory.standard`, a local instance of high priority in the file. For an affine scheme, `derivedCategoryB_derivedSheafHom_of_isPseudoCoherent_of_isAffine` transports the result for a ring spectrum along the canonical affine isomorphism. For general Y, restrict to the affine opens: derived internal Hom commutes with these restrictions, pseudo-coherence is preserved, and `derivedCategoryBPlus_restrictFunctor_mapDerivedCategory` preserves boundedness below and quasi-coherence of F. Quasi-coherence descends from the open cover. The conclusion here is quasi-coherence, not a uniform lower bound on the cohomological degrees of the output.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6H](https://stacks.math.columbia.edu/tag/0A6H) | `derivedCategoryB_derivedSheafHom_of_isPseudoCoherent` | part (1) on an arbitrary scheme: the derived internal Hom out of a pseudo-coherent object into an object of D⁺_QCoh has quasi-coherent cohomology sheaves |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/SchemeSheafPseudoCoherentHomQuasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
