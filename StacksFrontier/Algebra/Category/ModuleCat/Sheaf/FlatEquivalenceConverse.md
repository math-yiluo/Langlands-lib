# Flatness from local factorizations of relations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatEquivalenceConverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on (C,J), and F a sheaf of O-modules. The theorem `Stacks.SheafOfModules.isFlat_of_hasLocalSingleRelationFactorizations_freeUniverse` shows that F is flat if every finite single relation among its sections locally admits a finite-free factorization whose matrix annihilates that relation. Flatness is exactness of the sheaf tensor functor (−) ⊗ F.

The algebraic lemma `exists_relationData_of_rTensor_eq_zero` writes a tensor killed by f ⊗ 1 as Σᵢ zᵢ ⊗ sᵢ, with the f(zᵢ) expressed using a finite matrix of relations among the sᵢ. For a presheaf map f injective on sections, simultaneously factoring that matrix locally forces the restricted tensor to vanish by injectivity, on a covering sieve (`equalizerSieve_tensor_mem_of_localFiniteRelationFactorizations`); so f ⊗ F is locally injective (`isLocallyInjective_tensorRight_map_of_localFiniteRelationFactorizations`). The single-relation hypothesis supplies the finite-matrix hypothesis by `hasLocalSingleRelationFactorizations_iff_finite`. Sheafification takes the resulting locally injective maps to monomorphisms (`mono_shf_map_of_isLocallyInjective`), so the sheaf tensor functor preserves monomorphisms; with its right exactness this gives exactness.

The ring and module sections have the same value universe, independent of the site universes. Weak sheafification of abelian presheaves and its local-bijectivity characterization are assumed, as is compatibility of sheaves with forgetting commutativity of rings.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08FC](https://stacks.math.columbia.edu/tag/08FC) | `isFlat_of_hasLocalSingleRelationFactorizations_freeUniverse` | part (2) implies part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatEquivalenceConverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
