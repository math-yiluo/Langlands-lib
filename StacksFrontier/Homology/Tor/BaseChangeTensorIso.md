# Derived tensor and extension of scalars

Module `StacksFrontier.Homology.Tor.BaseChangeTensorIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : R →+* A` be a homomorphism of commutative rings; modules live in the common universe `max uR uA v`, so the ring universes are independent. `extensionOfScalarsCochain f` is degreewise extension of scalars on cochain complexes, and `IsTensorBaseChangeIso f K L e` says that an isomorphism of total complexes `e : (A ⊗_R K) ⊗_A (A ⊗_R L) ≅ A ⊗_R (K ⊗_R L)` is, on every summand `K^p ⊗ L^q`, the inverse of `TensorProduct.AlgebraTensorModule.distribBaseChange`.

## Main definitions and results

- `derivedExtensionScalarsTensorIso`: given derived tensor products `T_R`, `T_A` (data of type `DerivedTensorProductGeneral`) over R and A and a total derived extension of scalars `D` along f, a term of `DerivedExtensionScalarsTensorIso f T_R T_A D`. This is a natural isomorphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A` of functors on `D(R) × D(R)`, together with the statement that for K-flat K and L its component is identified, through the comparison maps of `T_R`, `T_A` and `D`, with an isomorphism of total complexes satisfying `IsTensorBaseChangeIso`.
- `isKFlat_tensor`: the total tensor product of two K-flat complexes is K-flat.
- `extensionScalars_preservesHomology`: if f is flat, extension of scalars `extensionScalars f` preserves homology.
- `derivedExtensionScalarsHomologyIso`: if f is flat, `Hⁱ` of the total derived extension of scalars is naturally `A ⊗_R Hⁱ(−)`.
- `derivedExtensionScalarsLocalizationHomologyIso`: if A is the localization of R at a submonoid S, then `Hⁱ(K ⊗ᴸ_R A)`, as an R-module, is naturally `Hⁱ(K)_S`, the functor `localizedModuleFunctor S`; `derivedExtensionScalarsAwayHomologyIso` is the case `A = R_g`. The identification of `A ⊗_R M` with `M_S` is `extensionScalarsLocalizedModuleNatIso`.

The tensor isomorphism is built on pairs of K-flat models: these localize to all pairs of objects of the derived category, and the degreewise base-change isomorphism, natural in both variables, descends; extension of scalars keeps K-flatness by `CochainComplex.StacksKFlat.ScalarBaseChange.kFlat_extendScalars`. For the homology isomorphism, flatness makes termwise extension invert quasi-isomorphisms, so the comparison of the total derived functor is an isomorphism; this does not use the tensor isomorphism.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [068I](https://stacks.math.columbia.edu/tag/068I) | `derivedExtensionScalarsTensorIso` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.5.4 | `extensionScalarsLocalizedModuleNatIso` | first identification |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/BaseChangeTensorIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
