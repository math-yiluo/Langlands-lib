# The linear system vanishing on a closed subscheme

Module `StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X over a commutative ring k, an ideal sheaf I with closed subscheme Z, and an invertible module L, `vanishingSections` is the kernel Vₙ of restriction from Γ(X,Lⁿ) to Γ(Z,Lⁿ|Z). The predicate `GeneratesOffSupport` requires its germs to span Lⁿ at every point of X ∖ Z. Sections of I Lⁿ lie in Vₙ, and I Lⁿ → Lⁿ is surjective on those stalks. The lemma `generatesOffSupport_of_isFinGen` therefore applies when I Lⁿ has finitely many global generators. For X locally Noetherian and L ample, these generators exist in large degrees by applying eventual global generation to I and passing from the tensor product to its image. This yields `exists_bound_generatesOffSupport` for X proper over a field.

Given generation and a basis of Vₙ indexed by Fin(N + 1), `toProjectiveSpaceOfVanishingSections` maps X ∖ Z to ℙ(Vₙ) over k. The basis spans the relevant stalks, so its nonvanishing opens cover the complement. On each chart divide by the corresponding basis section and glue by `homOfCover`, since ratios on overlaps differ by a common unit. Here ℙ(Vₙ) is `AlgebraicGeometry.projectiveSpaceOfModule` of Vₙ, reached from ℙᴺ_k by the coordinate isomorphism `coordIso`; `toProjectiveSpaceOfVanishingSections_comp_toSpec` shows the morphism lies over k. It is an immersion exactly when the underlying morphism to ℙᴺ_k is (`isImmersion_iff_isImmersion_toProjectiveSpaceOver`); the file does not prove that it is one. The module docstring also lists a separately named projective space of Vₙ and an existence statement for the morphism in all large degrees; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Bertini/VanishingLinearSystem.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 44 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SectionsVanishingOnSubscheme.exists_bound_hom_projectiveSpaceOfVanishingSections`, `Stacks.SectionsVanishingOnSubscheme.homOfLE_chartMap_left`, `Stacks.SectionsVanishingOnSubscheme.homOfLE_chartMap_right`, `Stacks.SectionsVanishingOnSubscheme.projectiveSpaceOfVanishingSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
