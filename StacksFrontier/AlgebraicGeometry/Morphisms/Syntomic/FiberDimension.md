# Dimension of fibres of a relative global complete intersection

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.FiberDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebra given by a relative global complete-intersection presentation with finitely many variables and relations, the local topological dimension of a fibre at each point is the number of variables minus the number of relations (`AlgebraicGeometry.fiberDimensionAt_eq_card_sub_card`). Base change to the residue field carries the presentation to the fibre, which becomes a global complete intersection over that field. On the spectrum of such an algebra the local dimension at every point equals the Krull dimension of the ring, and the presentation computes that dimension, with subtraction read in the natural numbers. The module docstring also announces local constancy of the fibre dimension of a syntomic morphism and syntomic morphisms of relative dimension d; the file does not hold them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02K0](https://stacks.math.columbia.edu/tag/02K0) | `fiberDimensionAt_eq_card_sub_card` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/FiberDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SyntomicOfRelativeDimension`, `AlgebraicGeometry.fiberDimensionAt_affine_eq_card`, `AlgebraicGeometry.isLocallyConstant_fiberDimensionAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
