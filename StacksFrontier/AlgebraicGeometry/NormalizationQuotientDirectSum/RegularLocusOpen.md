# The regular locus on a J-1 affine chart

Module `StacksFrontier.AlgebraicGeometry.NormalizationQuotientDirectSum.RegularLocusOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine open `U` of a scheme `X`, `isRegularLocalRing_localization_primeIdealOf_iff` identifies regularity of `X` at `x ∈ U` with regularity of the localization of `Γ(X, U)` at the prime `𝔭_x` corresponding to `x`, by the canonical isomorphism of that localization with the stalk. If `Γ(X, U)` is J-1 (`StacksIsJ1`), its regular locus in its prime spectrum is open. `isOpen_regularLocus_inter_affineOpen` pulls that open back along the affine chart and then uses that `U` is open in `X` to show that `regularLocus X ∩ U` is open in `X`. The J-1 hypothesis is on this chart. The module docstring announces openness of the regular locus and discreteness of the singular locus for a reduced one-dimensional Nagata scheme; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormalizationQuotientDirectSum/RegularLocusOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.discreteTopology_singularLocus`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.finite_singularLocus_inter_affineOpen`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.isClosed_singleton_of_not_mem_regularLocus`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.isJ0_of_isRegularRing`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.isJ2_of_isNagataRing_of_krullDimLE_one`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.isOpen_regularLocus`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.mem_regularLocus_of_mem_genericPoints`, `Stacks.AlgebraicGeometry.NormalizationQuotientDirectSum.ringKrullDim_affineOpen_le_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
