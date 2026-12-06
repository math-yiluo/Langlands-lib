# Local null homotopy of a map out of a strictly perfect complex, on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfectRestriction.LocalNullHomotopyOverSlices`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space with all universes equal and α : E → F a map of ℤ-indexed complexes of 𝒪_X-modules. `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_isZero_homology` (Tag 08C7, part (2)) states: if E is strictly perfect, Eⁱ = 0 for i < a and Hⁱ(F) = 0 for i ≥ a, then every point of X has an open neighbourhood U over which α is null-homotopic. Restriction to U is `SheafOfModules.overFunctor` to modules over the slice sheaf of rings over U, applied degreewise.

The theorem restates `Stacks.Cohomology.LocalNullHomotopy.exists_local_homotopy_zero_of_isZero_homology` under the ringed-space namespace; the proof lives there.

The module docstring also announces a separate statement for an acyclic target, which the file does not contain.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08C7](https://stacks.math.columbia.edu/tag/08C7) | `exists_local_homotopy_zero_of_isZero_homology` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 4.1 | `exists_local_homotopy_zero_of_isZero_homology` | ringed space |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/LocalNullHomotopyOverSlices.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_acyclic`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
