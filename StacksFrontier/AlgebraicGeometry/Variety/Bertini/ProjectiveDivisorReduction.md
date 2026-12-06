# Closed immersions into H-projective schemes

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.ProjectiveDivisorReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : H → X` be a closed immersion of schemes and `f : X → S` H-projective, in the sense of `IsProjectiveMorphism`. Then `Stacks.SectionsVanishingOnSubscheme.isProjectiveMorphism_comp_of_isClosedImmersion` proves that `f ∘ i` is H-projective. Compose i with the closed immersion `X → ℙ_S^n` witnessing H-projectivity; the composite is a closed immersion and its structure morphism is `f ∘ i` by associativity. This statement does not construct a divisor or require a field base. The module docstring announces the Bertini step of Tag 0FH7, a projective, smooth and geometrically irreducible divisor through two rational points of a projective variety; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/ProjectiveDivisorReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionsVanishingOnSubscheme.exists_ne_ne_of_topologicalKrullDim`, `Stacks.SectionsVanishingOnSubscheme.exists_projective_smooth_geometricallyIrreducible_curve_pair`, `Stacks.SectionsVanishingOnSubscheme.exists_projective_smooth_geometricallyIrreducible_divisor_pair`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
