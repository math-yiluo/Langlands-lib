# Multiplication by a global section as an elementary tensor

Module `StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with commutative structure sheaf, weak sheafification of abelian presheaves, and `WEqualsLocallyBijective`, `toTensorSection_comp_whiskerLeft_val` proves naturality in the second argument of the comparison from sectionwise tensors to the sheaf tensor. `toTensorSection_unit_comp_rightUnitor_val` compares the right unitors via the unit of sheafification. The two identities use the naturality and triangle identities of sheafification and the monoidal functor coherence laws. `mulRight_val_eq` consequently writes multiplication by `f : 𝟙_ ⟶ G`, the morphism `(ρ_ F).inv ≫ F ◁ f`, as the sectionwise construction followed by the tensor comparison.

For a scheme `X`, `monoidalUnitSection X U` is the image of `1 ∈ Γ(X, U)` under the sheafification unit, a section of `𝟙_ X.Modules` over `U`. For arbitrary `F`, `G`, `f : 𝟙_ X.Modules ⟶ G` and `m ∈ Γ(F, U)`, `mulSec_eq_tensorSection` states `mulSec F f m = tensorSection F G m (f.app U (monoidalUnitSection X U))`: multiplying `m` by `f` gives the image of `m ⊗ f_U(1)` in `Γ(F ⊗ G, U)`. The proof evaluates `mulRight_val_eq` at `m`, where the inverse presheaf right unitor takes `m` to `m ⊗ 1`; no invertibility or nonvanishing is required.

The module docstring also announces the same identification with the second factor written as the restriction to `U` of the global section of `f`; that form is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionProduct/MulSecFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 15 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SectionProduct.app_monoidalUnitSection_eq_map_globalSection`, `Stacks.SectionProduct.globalSection_eq_app_monoidalUnitSection`, `Stacks.SectionProduct.map_monoidalUnitSection`, `Stacks.SectionProduct.mulSec_eq_tensorSection_globalSection`, `Stacks.SectionTensorFormula.sheafifyCounit_inv_val`, `Stacks.SectionTensorFormula.tensorSheafIsoTensorObj_hom_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
