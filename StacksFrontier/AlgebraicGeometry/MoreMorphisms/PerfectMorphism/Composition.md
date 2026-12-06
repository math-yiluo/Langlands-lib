# Composition of perfect morphisms

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For perfect morphisms f : X → Y and g : Y → Z, `perfect_comp` proves perfectness of their composite (Tag 0689). The proof takes an affine cover of Z and affine covers of its preimages in Y; all affine opens inside the successive preimages under f give affine covers for the composite. The section map on such a chart is a composite of perfect ring maps.

At the algebra level, pseudo-coherence composes and finite Tor dimension follows by adding the Tor-amplitude intervals for the two maps. This uses the derived tensor composition formula and the unit in the middle algebra to identify the resulting composite module. The affine cover criterion then gives perfectness of the scheme morphism. `perfect_comp` is registered as an instance. The module docstring also lists the `IsStableUnderComposition` form and composition with étale morphisms, which are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0689](https://stacks.math.columbia.edu/tag/0689) | `perfect_comp` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Perfect.isStableUnderComposition`, `AlgebraicGeometry.Perfect.respectsLeft_etale`, `AlgebraicGeometry.Perfect.respectsRight_etale`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
