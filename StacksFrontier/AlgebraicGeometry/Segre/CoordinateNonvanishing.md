# Nonvanishing loci of Segre coordinates

Module `StacksFrontier.AlgebraicGeometry.Segre.CoordinateNonvanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On ℙⁿ over ℤ, the nonvanishing locus of the `i`-th coordinate section of `𝒪(1)` is the standard open `D₊(Xᵢ)` (`nonvanishingOpen_coordinateSection_eq_basicOpen`). The proof applies `Stacks.ProjTwistSection.nonvanishingOpen_homogeneousSection_eq_basicOpen`, whose covering hypothesis is that every point lies in `D₊(g)` for some degree-one `g` (`exists_mem_basicOpen_coordinate`, from Tag 01NG: the `D₊(Xᵢ)` cover). The tensor section `XᵢYⱼ` defining a Segre coordinate is nonvanishing precisely on `pr₁⁻¹D₊(Xᵢ) ⊓ pr₂⁻¹D₊(Yⱼ)` (`nonvanishingOpen_segreSection_eq_inf_basicOpen`). The same equality holds for the indexed Segre nonvanishing chart after translating its index to the corresponding pair (`nonvanishingChart_segreSections_eq_inf_basicOpen`). The module docstring also announces the same description of the preimage under the Segre morphism of a standard open of the target; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/CoordinateNonvanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Segre.segreMorphism_preimage_standardOpen_eq_inf_basicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
