# Degree-zero comparison for a right derived functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorDegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be abelian categories with derived categories, A with enough injectives, and w : A ⥤ B an additive left exact functor. Let Rw : D(A) ⥤ D(B) be a triangulated functor commuting with shifts, with a natural transformation α : `w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⟶ Qh ⋙ Rw` of functors on the homotopy category K(A). Write Sᵢ X for X concentrated in degree i. The comparison `Stacks.DerivedFunctor.singleUnitHomology` is Hⁱ applied to α at the complexes Sᵢ X; `singleUnitSourceIso` identifies its source with w.

If Rw(S₀ X) has no cohomology in negative degrees for every X, and α is invertible at S₀ J for every injective J, `Stacks.DerivedFunctor.derivedZeroNatIso` gives H⁰ ∘ Rw ∘ S₀ ≅ w. The vanishing and the long exact cohomology sequence make H⁰ ∘ Rw ∘ S₀ left exact (`preservesFiniteLimits_singleCompDerivedCompHomology`); each X is the kernel of a map between injectives, and left exactness of both functors carries the isomorphism from the injectives to X (`isIso_singleUnitHomology_app`). Shifting gives Hⁱ ∘ Rw ∘ Sᵢ ≅ w for every i in `Stacks.DerivedFunctor.derivedDegreeNatIso`.

`Stacks.DerivedFunctor.derivedDegreeNatIsoOfKInjective` assumes moreover that (Rw, α) is a right derived functor of w along Qh (`IsRightDerivedFunctor`) and that every complex has a quasi-isomorphism to a K-injective complex; then α is invertible at S₀ J for J injective, since S₀ J is K-injective (`isIso_unit_app_single_of_injective`). The bound on negative cohomology and the triangulated and shift structures are still assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorDegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
