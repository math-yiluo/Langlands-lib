# Comparing absolute cohomology and higher direct image vanishing

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.StalkVanishingCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isZero_cohomology_iff_isZero_rightDerivedPlus_pushforward`: for a quasi-compact quasi-separated morphism g : X₀ ⟶ Y₀ with affine target, a quasi-coherent module F on X₀ and i ∈ ℤ, the cohomology Hⁱ(X₀, F) vanishes if and only if the higher direct image Rⁱg_*F is zero. The two implications are imported lemmas, combined here. The affine-target comparison (Tag 01XK) identifies the absolute cohomology with global sections of the higher direct image; that sheaf is quasi-coherent (Tag 01XJ), and on an affine scheme global sections detect its vanishing. The reverse implication follows by taking sections of the zero object.

The module docstring also announces a three-way equivalence with the vanishing of every stalk of Rⁱg_*F; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/StalkVanishingCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_cohomology_iff_forall_isZero_stalk_rightDerivedPlus`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_cohomology_of_forall_isZero_stalk_rightDerivedPlus`, `Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_stalk_of_isZero_module`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
