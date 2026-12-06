# From chain homothety to derived homothety

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.Homothety`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring. For a complex `I` of `R`-modules, the scalar homothety `R[0] ⟶ Hom^•_R(I, I)` sends `a` in degree 0 to the cochain `a • 𝟙 I`.

- `Dualizing.homothetyModel`, `Dualizing.homothetyAddGrp`: the scalar homothety in complexes of `R`-modules and of abelian groups (`…_f_zero_apply` give the degree-0 formula). `Dualizing.quasiIso_homothetyModel_iff`, `Dualizing.quasiIso_homothetyAddGrp_iff`: each is a quasi-isomorphism if and only if the universe-lifted version `homothety I` used in the definition of a dualizing complex is, since the forgetful and lifting functors preserve homology and reflect isomorphisms (`quasiIso_iff_of_comp_map`).
- `Dualizing.homothetyModel_precomp`: the scalar homothety of `I` followed by precomposition with `f : P ⟶ I` is the morphism `Φ` of Stacks Tag 0A62 out of `P` followed by postcomposition with `λ_P ≫ f`; both send `a` to `a • f` (`Dualizing.singleUnitorTensor_apply` computes the left unitor).
- `Dualizing.isIso_derivedHomothety_of_injectiveRepresentative`: if `ω ≅ I` with `I` a bounded-below complex of injectives whose homothety is a quasi-isomorphism, the derived homothety `R ⟶ RHom_R(ω, ω)` is an isomorphism. The proof takes a K-flat resolution `g : L ⟶ I`; precomposition with `g` is a quasi-isomorphism of Hom complexes because `I` is K-injective, so the `Φ`-composite out of `L` is one, and `isIso_derivedHomothety_of_quasiIso` applies.

The module docstring also announces the corollary for a dualizing complex, which the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/Homothety.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.isIso_derivedHomothety_of_isDualizingComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
