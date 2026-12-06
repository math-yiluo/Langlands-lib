# Pseudo-coherent complexes and derived objects

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.SheafLevel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`restrictModules` is the module restriction functor to an open subspace of a ringed space, and `restrictComplex` applies it degreewise.

A complex is m-pseudo-coherent (`IsPseudoCoherentComplexFrom`) if every point has an open neighbourhood on which a strictly perfect complex maps to its restriction, inducing isomorphisms in cohomology above m and an epimorphism in degree m. `IsPseudoCoherentComplex` requires this for every integer m.

A derived object is m-pseudo-coherent (`IsPseudoCoherentFrom`) if it is isomorphic to the image of such a complex in the derived category. `IsPseudoCoherent` asks for a representative that is itself pseudo-coherent. These are the definitions in Tag 08CB.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CB](https://stacks.math.columbia.edu/tag/08CB) | `IsPseudoCoherentComplexFrom` | part (1) |
| [08CB](https://stacks.math.columbia.edu/tag/08CB) | `IsPseudoCoherentComplex` | part (2) |
| [08CB](https://stacks.math.columbia.edu/tag/08CB) | `IsPseudoCoherentFrom` | part (3), m-pseudo-coherent |
| [08CB](https://stacks.math.columbia.edu/tag/08CB) | `IsPseudoCoherent` | part (3), pseudo-coherent |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/SheafLevel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
