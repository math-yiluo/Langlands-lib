# Regular Nagata local surfaces have rational singularities

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RegularLocalRingRational`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Blowing up the vanishing ideal of a closed point with two-dimensional regular local ring preserves regularity when all original stalks are regular (`isRegularLocalRing_stalk_blowUp`). Away from the center this follows from the stalk isomorphism; over the center it uses the blowup of the local spectrum in the maximal ideal. For a locally Noetherian base whose closed-point stalks have dimension two, and whose center has a regular stalk, the closed points of the blowup again have two-dimensional stalks (`ringKrullDim_stalk_blowUp_of_isClosed`).

The invariants for normalized point-blowup chains (`normalizedBlowUpChain_invariant`) over the spectrum of a two-dimensional regular local ring include integrality, properness, birationality, regular stalks, dimension two at closed points, and vanishing first structure-sheaf cohomology. For a Nagata regular local ring `A` of dimension two, `definesRationalSingularity_of_isRegularLocalRing_of_isNagataRing` dominates a normal modification of `Spec A` by such a chain (Tag 0BBT, where the Nagata hypothesis enters) and embeds its `H¹(X, 𝒪_X)` into that of the chain's last member (Tag 0AXF), which vanishes; so `A` defines a rational singularity. The domain instance that `DefinesRationalSingularity` needs is supplied explicitly by `IsRegularLocalRing.stacks_isDomain`.

The module docstring also names a `letI` restatement `definesRationalSingularity_of_isRegularLocalRing_of_ringKrullDim_eq_two` and conditional forms of the argument in other modules; none of them is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B4Q](https://stacks.math.columbia.edu/tag/0B4Q) | `definesRationalSingularity_of_isRegularLocalRing_of_isNagataRing` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.4.4 | `isRegularLocalRing_stalk_blowUp` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/RegularLocalRingRational.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
