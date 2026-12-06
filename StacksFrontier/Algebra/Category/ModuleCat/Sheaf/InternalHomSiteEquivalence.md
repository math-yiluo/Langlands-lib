# Equivalences of module sheaves on corresponding slices

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `e : Y.C ≌ X.C` be an equivalence between the underlying categories of ringed sites `Y` and `X`, continuous in both directions. The functors induced on the slices at `W` and `e(W)` are continuous (`CategoryTheory.Over.postEquivFunctorIsContinuous` and `postEquivInverseIsContinuous`).

Structure maps `φ : O_Y ⟶ e_* O_X` and `ψ : O_X ⟶ (e⁻¹)_* O_Y` of sheaves of rings are localized at `W` by `Stacks.SheafOfModules.InternalHom.siteEquivPhiOver` and `siteEquivPsiOver`, which whisker them along the slice projections. If `φ` and `ψ` satisfy the counit and unit compatibilities `H₁` and `H₂`, these hold componentwise for the localized maps, so `siteEquivModulesOver` gives an equivalence of the categories of module sheaves on `X/e(W)` and `Y/W`, at any module universe.

If `φ` is an isomorphism, so is its map of underlying presheaves (`isIso_hom_of_isIso`), and `psiOfIso` constructs the reverse map by transporting along the counit and applying the inverse of `φ` whiskered along `e⁻¹`. The lemmas `psiOfIso_counit` and `psiOfIso_unit` verify the two compatibilities by cancellation, naturality and the triangle identity. The module docstring also announces an internal-Hom comparison; the file does not state that comparison.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomSiteEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 9 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.siteEquivInternalHomHom`, `Stacks.SheafOfModules.InternalHom.siteEquivInternalHomIso`, `Stacks.SheafOfModules.InternalHom.siteEquivInternalHomIsoOfIso`, `Stacks.SheafOfModules.InternalHom.siteEquivInternalHomIso_hom_app`, `Stacks.SheafOfModules.InternalHom.siteEquivSection`, `Stacks.SheafOfModules.InternalHom.siteEquivSectionEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
