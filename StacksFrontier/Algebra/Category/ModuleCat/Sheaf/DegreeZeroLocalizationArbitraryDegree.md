# Degree-zero localization at a homogeneous element

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R graded by ℕ, an integer-graded R-module M and a homogeneous f of degree d, `degreeZeroLocalization_exists_fraction_of_degree` represents every degree-zero localized module element by x/fⁿ with x of degree nd. Conversely `mk_mem_degreeZeroLocalization_of_degree` places every such fraction in the zero piece. `fractionValueOfDegree` evaluates a family of additive maps eₙ on M at a chosen representative x/fⁿ; the file proves nothing about independence of that choice.

For the ring, `homogeneousLocalizationLiftOfDegree` constructs a ring map from additive maps eₙ from R to a commutative target ring preserving the unit and products in the matching degrees and satisfying eₙ₊ₖ(fᵏx) = eₙ(x) for x of degree nd. Cross multiplication after an extra power of f proves independence of the representative. The lift is injective if every matching-degree numerator mapped to zero is killed by a power of f, and surjective if every target element has such a numerator. The denominator degree need not be one.

The module docstring also announces the lift of such a family to an additive map out of the degree-zero localized module, its value on fractions and its semilinearity, and the criterion for a fraction to vanish; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DegreeZeroLocalizationArbitraryDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 17 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.degreeZeroLocalizationLiftOfDegree`, `Stacks.SheafOfModules.degreeZeroLocalizationLiftOfDegree_fraction`, `Stacks.SheafOfModules.degreeZeroLocalizationLiftOfDegree_smul`, `Stacks.SheafOfModules.eq_zero_iff_exists_pow_smul_eq_zero`, `Stacks.SheafOfModules.fractionValueOfDegree_eq`, `Stacks.SheafOfModules.fraction_values_eq_of_degree`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
