# The nonvanishing open of a homogeneous section of 𝒪(1)

Module `StacksFrontier.AlgebraicGeometry.ProjTwistSection.NonvanishingEq`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the invertible degree-one twist, `nonvanishingOpen_homogeneousSection_eq_basicOpen` identifies the nonvanishing locus of the section f/1 for a degree-one element f with D₊(f), assuming Proj is covered by degree-one standard opens.

The containment of D₊(f) in the locus needs no covering hypothesis. For the reverse containment (`nonvanishingOpen_homogeneousSection_le_basicOpen`, from the pointwise `mem_basicOpen_of_mem_nonvanishingOpen_homogeneousSection`), work at a point of D₊(g) with g also of degree one. If f/1 generates the twist near the point, a local function multiplies it to the generator g/1. In the localization at the complement of the point's homogeneous prime, g is a unit, so f is a unit there as well, placing the point in D₊(f).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.3.3 | `mem_basicOpen_of_mem_nonvanishingOpen_homogeneousSection` | (f) |
| EGA | II 3.3.3 | `nonvanishingOpen_homogeneousSection_le_basicOpen` | (f) |
| EGA | II 2.6.3 | `nonvanishingOpen_homogeneousSection_eq_basicOpen` | Degree d = 1 |
| EGA | II 3.3.3 | `nonvanishingOpen_homogeneousSection_eq_basicOpen` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistSection/NonvanishingEq.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
