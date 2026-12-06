# Uniform upper bound for derived direct image

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.UniformBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be quasi-compact and quasi-separated, with Y quasi-compact. `exists_isLE_derivedPushforward_obj` gives one integer N such that, for every object E of D(𝒪_X) with quasi-coherent cohomology and every b, the condition Hⁱ(E) = 0 for i > b implies Hⁱ(Rf_*E) = 0 for i > b + N. The derived categories are those of the model `HasDerivedCategory.standard`, made a local instance of high priority in the file. The proof rewrites `AlgebraicGeometry.exists_isZero_homology_derivedPushforward`, which gives vanishing in degrees ≥ b + N′, in the language of the upper truncation bound, with N = N′ − 1. The theorem does not assert quasi-coherence of the cohomology of the image. The module docstring also lists two identifications of spellings of D_QCoh and of Rf_*, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08D5](https://stacks.math.columbia.edu/tag/08D5) | `exists_isLE_derivedPushforward_obj` | part (2), in the duality spelling |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.derivedPushforward_eq_ringedSpace`, `Stacks.Duality.quasiCoherentDerivedCategory_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
