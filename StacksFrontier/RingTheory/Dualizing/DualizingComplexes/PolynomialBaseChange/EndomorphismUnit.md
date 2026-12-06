# Recognizing invertible canonical homothety from the endomorphism object

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.PolynomialBaseChange.EndomorphismUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Auxiliary results for the one-variable polynomial base change of dualizing complexes.

- `Dualizing.isIso_canonicalHomothety_of_endomorphism_iso_unit`: let `K` be an object of the derived category of `R`-modules and `D` the derived internal Hom adjunction `StacksDraft.DerivedHom.DerivedInternalHom.Model.adjunction R`. If the internal endomorphism object `D.hom.obj (op K, K)` is isomorphic to the tensor unit `U`, then the canonical homothety `U ⟶ D.hom.obj (op K, K)`, the map corresponding to `𝟙 K`, is an isomorphism.

The given isomorphism `h` is not assumed to be the canonical map. The proof builds `R`-linear equivalences `End U ≃ R` (from the fully faithful single-complex functor) and `Hom(U, D.hom.obj (op K, K)) ≃ End K`, so that `End K` is free of rank one over `R` and `algebraMap R (End K)` is bijective. Hence composition with the canonical map `c` is a bijection `End U → Hom(U, D.hom.obj (op K, K))`; from this, `c ≫ h.hom` has a two-sided inverse, and `c` is an isomorphism.

The other declarations are private: `isDualizingComplex_of_canonicalHomothety` (over a Noetherian ring, finite injective dimension, finitely generated cohomology and an invertible canonical homothety make `K` dualizing), comparisons of the derived tensor unit under exact lax monoidal functors, restriction along a ring isomorphism and extension of scalars to `R[x]` (`unitIsoMapDerivedCategory`, `restrictScalarsUnitIso`, `polynomialExtensionUnitIso`), the transport of the unit condition through `ULift` (`transportedEndomorphismIsoUnit`, `liftedEndomorphismIsoUnitOfTransported`), and lemmas on scalar multiplication used above. Derived categories are taken at the standard model.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/PolynomialBaseChange/EndomorphismUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
