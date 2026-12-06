# From cohomology vanishing to higher direct image vanishing

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.AffineBaseCohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact, quasi-separated morphism `g : X₀ ⟶ Y₀` to an affine scheme, `isZero_rightDerivedPlus_pushforward_of_isZero_cohomology` shows that if the cohomology `Hⁱ(X₀, F)` of a quasi-coherent sheaf vanishes in a degree, so does its higher direct image `Rⁱ g_* F`. The higher direct image is quasi-coherent (Tag 01XJ), and its global sections identify with the cohomology after restriction of scalars along `g^♯` (Tag 01XK); vanishing of global sections on the affine target detects the zero sheaf.

`isZero_rightDerivedPlus_pushforward_of_cohomology_vanishing` converts a supplied vanishing of cohomology above `d` for proper morphisms onto affine schemes with all fibres of dimension at most `d` into the same vanishing for higher direct images; the fibre bound is only carried along. Feeding this to `isZero_stalk_rightDerivedPlus_of_affine_base`, `isZero_stalk_rightDerivedPlus_of_cohomology_vanishing` gives, for a proper `f : X ⟶ Y` whose fibre over `y` has dimension at most `d`, vanishing of the stalk at `y` of `Rⁱ f_* F` for `i > d`, part (1) of Tag 0E7D under that hypothesis. The file does not prove the input cohomology vanishing. The module docstring also lists the corresponding form of part (2) of Tag 0E7D, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/AffineBaseCohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TopDegreeBaseChange.exists_isAffineOpen_vanishing_of_cohomology_vanishing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
