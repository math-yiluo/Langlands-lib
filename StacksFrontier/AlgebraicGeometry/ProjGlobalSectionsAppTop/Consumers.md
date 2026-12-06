# Naturality and unit invariance of projective maps from sections

Module `StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Consumers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A family of n + 1 global functions spanning the unit ideal defines `toProjectiveSpaceAtUniverse`, a morphism to integral projective n-space. `hasPullbackNaturality` proves the statement `HasPullbackNaturality`: the morphism of the family pulled back along any g : Y ⟶ X is the composite of g with the morphism of the family. `hasUnitInvariance` proves `HasUnitInvariance`: multiplying all functions by a common global unit does not change the morphism. On the nonvanishing chart of the i-th function, affineness reduces equality to equality on fractions p / Tᵢᵏ. Pullback respects restrictions and inverses; for scaling, `eval₂_of_isHomogeneous` supplies the same factor uᵏ in numerator and denominator.

For an invertible module L on X and n + 1 global sections generating each stalk, `exists_hom_projectiveSpaceOver_of_generatesStalks` gives, for every f : X ⟶ S, a morphism X ⟶ ℙⁿ_S lying over f. On the nonvanishing open of a section, the composite to integral projective space is the morphism of the family of ratios with that section as denominator. This is the morphism of Tag 01NE with its chart description; the result states existence and this chart formula, not a representing equivalence.

## References

Stacks Project, Tag 01NE.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjGlobalSectionsAppTop/Consumers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 17 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjGlobalSectionsAppTop.coeffHom_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
