# Properness of the first map in Stein factorization

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Proper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proper morphism `f : X → S`, `Stacks.SteinFactorization.isProper_toNormalization` proves that `X → f.normalization`, the first map of the relative normalization factorization, is proper. Its composite with `f.fromNormalization` equals f. Universal closedness is inherited by the first factor in this factorization, and separatedness and local finite type follow by cancellation from the proper composite. The conclusion is properness of the first map, not geometric connectedness of its fibers.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03H2](https://stacks.math.columbia.edu/tag/03H2) | `isProper_toNormalization` | proper_first_map |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/Proper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
