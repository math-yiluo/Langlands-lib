# The degreewise presentation complex of a graded algebra

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a site with a commutative ring sheaf whose underlying ring presheaf is a sheaf, suppose weak sheafification of abelian groups exists and its weak equivalences are the locally bijective maps. Then `tensorSheafDesc` descends a map out of the presheaf tensor product to the sheaf tensor product. By `tensorSheaf_hom_ext`, equality of maps out of the latter can be checked on images of local pure tensors, using the sheafification adjunction.

For a graded sheaf algebra A with a generator map `ι : M₁ → A₁`, `generatorMul` multiplies a local generator with a section of degree k. Given `q : M₂ → M₁` and `p : M₁ → M` with `pq = 0`, a generator map `κ : M ⟶ B.piece 1` to a target graded algebra B gives a comparison from A when A is universal for the specified predicate and the composite κ ∘ p satisfies it. The degree-one image of each relation vanishes, so `generatorMul_comp_descComp_eq_zero` proves the zero composite on pure tensors. The resulting `presentationShortComplex` is `M₂ ⊗ A_k → A_(k + 1) → B_(k + 1)`; `symmetricPresentationShortComplex` takes A symmetric on M₁ and requires the images of κ to commute pairwise. No exactness assertion is made here. The module docstring also announces the exterior-power instance of the complex and a degree-one epimorphism statement; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PowerPresentationSequences.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 22 are kept. The 6 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedAlgebra.IsExteriorAlgebra.comp_iso`, `SheafOfModules.GradedAlgebra.IsUniversal.epi_descComp_app_one`, `SheafOfModules.GradedAlgebra.exteriorPresentationShortComplex`, `SheafOfModules.GradedAlgebra.presentationShortComplex_f_unit`, `SheafOfModules.GradedAlgebra.squareZero_comp`, `SheafOfModules.zero_val_app_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
