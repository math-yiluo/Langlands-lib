# Finite-presentation factorizations by descent of generators

Module `StacksFrontier.AlgebraicGeometry.FiniteTypeClosedInFinitePresentation.Glueing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose X is the limit of a cofiltered system of finite-type schemes over Spec ℤ with affine transitions, and f : X ⟶ S is locally of finite type. The theorem `exists_finitePresentation_isImmersion_of_isLimit` factors f as an immersion followed by a morphism of finite presentation. Choose finitely many affine charts on X lying over affine opens in S and descend the source charts and their algebra generators to one stage, using `exists_common_stage_appTop_eq` for the sections. The base change of that stage to S is the intermediate scheme. The lifted map is an immersion by `isImmersion_pullback_lift_of_generators`: on the chosen pullback opens the restrictions are closed immersions, the ring maps being surjective because their images contain the generators, and `isImmersion_of_forall_exists_isClosedImmersion_resLE` shows that a morphism restricting to closed immersions over opens that cover its image is an immersion.

For a quasi-compact quasi-separated X, `exists_finitePresentation_isImmersion_of_isOneAffineOpenStep` supplies the required limit presentation from the one-affine-open approximation hypothesis. With S also quasi-separated, `exists_finitePresentation_isClosedImmersion_of_isOneAffineOpenStep` strengthens the factorization to a closed immersion, using the closed-immersion refinement of a finite-presentation immersion factorization. Neither statement here discharges the one-affine-open hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteTypeClosedInFinitePresentation/Glueing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
