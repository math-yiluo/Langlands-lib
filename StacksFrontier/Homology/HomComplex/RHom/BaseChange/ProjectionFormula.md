# The projection formula for extension followed by restriction

Module `StacksFrontier.Homology.HomComplex.RHom.BaseChange.ProjectionFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All declarations are private, apart from two local instances making restriction of scalars a left and a right adjoint. For a map of commutative rings `f : R →+* A` (rings and modules in one universe):

- Projection formula. `extensionRestrictionIso`: extension followed by restriction of scalars on modules is tensoring over R with A. `extensionRestrictionComplexIso` is the same on complexes, with A placed in degree 0, and `extensionRestrictionComplexIso_hom_app_f` gives its components. `derivedExtensionRestrictionIso`: for any left derived extension functor F, res ∘ F is isomorphic in the derived category to derived tensoring with A; `derivedExtensionRestrictionIso_hom_app` computes it on K-flat complexes. `extensionRestrictionResolutionIso` replaces A by a K-flat resolution P → A, so that res F(L) ≅ P ⊗ L, with its naturality and its compatibility with the counit (`extensionRestrictionResolutionIso_counit`). Helpers: `tensorSingleIso`, `kFlatNatIso` (a natural isomorphism given on K-flat complexes descends to the derived category, `kFlatNatIso_hom_app`), `extensionRestrictionCounit_naturality`.
- Unit comparisons, for an adjunction F ⊣ U and a map e : U ⋙ H ⟶ J ⋙ U. Changing the left adjoint conjugates the unit-induced comparison by the canonical isomorphism of left adjoints (`unitComparison_leftAdjointUniq`), so its invertibility does not depend on the left adjoint (`isIso_unitComparison_iff`). `restrict_unitComparison_eq` factors the restricted comparison through a map δ when e is linear for the action `projectionAction` given by a projection isomorphism; `unitComparison_linear_of_iso` and `linear_comparison_of_conjugates` let this linearity be checked on a representative. `unitComparison_transport`, `unitComparison_scalar_unit`, `scalarRestriction_counit` and `scalarRestriction_map` transport these comparisons along equivalences, and `counit_fac_of_unit_fac` computes the counit of a derived adjunction normalized by its unit.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom/BaseChange/ProjectionFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
