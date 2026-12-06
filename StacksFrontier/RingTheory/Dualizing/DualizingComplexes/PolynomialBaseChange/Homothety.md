# Homothety under isomorphisms of derived objects

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.PolynomialBaseChange.Homothety`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Auxiliary results for the one-variable polynomial base change of dualizing complexes. For an object `K` of the derived category of `R`-modules, the canonical homothety is the map from the tensor unit to the derived internal endomorphism object of `K` (for `StacksDraft.DerivedHom.DerivedInternalHom.Model.adjunction R`) that corresponds to `𝟙 K`.

- `Dualizing.isIso_canonicalHomothety_of_iso`: if `K ≅ L` and the canonical homothety of `K` is an isomorphism, so is that of `L`. The proof shows that the canonical map of `L` is that of `K` followed by the image of `(e.inv.op, e.hom)` under the internal Hom bifunctor, using naturality of the identification of maps out of the unit with maps `K ⟶ L`.

The remaining declarations are private. The main ones: `isIso_homZeroEquiv_symm_id_iff`, that for a K-injective complex `I` the canonical homothety of its class is an isomorphism if and only if the homothety `R → Hom^•(I, I)` is a quasi-isomorphism (proved through a K-flat resolution of `I`); the transport of this homothety condition along restriction of scalars by a ring isomorphism and along universe lifting (`homothetyQuasiIso_restrictScalars_general`, `homothetyQuasiIso_ulift_change`, `isIso_canonicalHomothety_restrictScalars`, `isIso_canonicalHomothety_ulift_change`). Derived categories are taken at the standard model.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/PolynomialBaseChange/Homothety.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 27 are kept. The 4 left out are not needed by the results for which the extract is made: `Dualizing.additiveHomothety_f_zero_apply_source`, `Dualizing.moduleHomothety_eq_Phi`, `Dualizing.moduleHomothety_f_zero_apply`, `Dualizing.moduleHomothety_f_zero_apply_source`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
