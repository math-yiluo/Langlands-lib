# The nonvanishing locus over an affine base open

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.AffineRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be a `GradedPowerMap` for a graded sheaf algebra on S and `f : T → S`, with values in powers of an invertible module on T. If `x ∈ T` lies over an affine open `V ⊆ S` and some degree-n section defined on another base open has value nonvanishing at x, `exists_section_over_of_mem` gives a degree-n section over V still nonvanishing at x. Restrict to a basic open in the overlap and clear a power of its defining function using quasi-coherence; that function is a unit at x after pullback.

The open `coveringOpenOver` is the union of the nonvanishing opens from positive-degree sections over V. By `coveringOpen_inf_preimage_eq` it equals the global covering open intersected with `f⁻¹V` when V is affine. The same identity controls restriction between nested affine opens (`coveringOpenOver_inf_preimage_eq`), and `preimage_toBase_eq` and `image_preimage_toBase_eq` restate it along the morphism `toBase` from the covering open to S. The module docstring also announces that the opens `coveringOpenOver V` cover the global covering open; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/AffineRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.iSup_coveringOpenOver_eq_coveringOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
