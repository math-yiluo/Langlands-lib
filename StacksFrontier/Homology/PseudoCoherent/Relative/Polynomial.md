# Pseudo-coherence under polynomial evaluation at zero

Module `StacksFrontier.Homology.PseudoCoherent.Relative.Polynomial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction of scalars along R[X]→R sending X to zero preserves and reflects m-pseudo-coherence of a derived object, as stated by `isPseudoCoherentFrom_iff_restrictScalars_polynomial_evalZero`. The module R over R[X] has a finite free resolution given by multiplication by X followed by evaluation at zero: multiplication by X is injective and the augmentation kernel is (X). This establishes the module pseudo-coherence input for the restriction-of-scalars comparison.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [065G](https://stacks.math.columbia.edu/tag/065G) | `isPseudoCoherentFrom_iff_restrictScalars_polynomial_evalZero` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Relative/Polynomial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
