# H-projectivity under source isomorphism

Module `StacksFrontier.AlgebraicGeometry.ProperRelativeAmpleProjective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `e : A′ ≅ A` be an isomorphism of schemes and `g : A → B` an H-projective morphism (`IsProjectiveMorphism g`). The theorem `Stacks.ProperRelativeAmpleProjective.isProjectiveMorphism_iso_hom_comp` makes `e.hom ≫ g : A′ ⟶ B` H-projective. A closed immersion i : A → ℙⁿ_B over B yields the closed immersion `e.hom ≫ i` over B, and the factorization equality follows by associativity.

The module docstring announces Tag 0B5N, local projectivity of a proper morphism with a relatively ample invertible module, and the steps towards it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperRelativeAmpleProjective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ProperRelativeAmpleProjective.isLocallyProjectiveMorphism_of_isProper_of_isRelativelyAmple`, `Stacks.ProperRelativeAmpleProjective.isLocallyProjective_of_isProper_of_exists_isRelativelyAmple`, `Stacks.ProperRelativeAmpleProjective.isLocallyProjective_of_isProper_of_isRelativelyAmple`, `Stacks.ProperRelativeAmpleProjective.isProjectiveMorphism_of_isProper_of_hasImmersionTwistOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
