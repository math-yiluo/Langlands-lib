# Dualizing modules and quotients after base change

Module `StacksFrontier.RingTheory.Dualizing.DualizingRingModuleQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Rings are commutative and in one universe; a dualizing module is `Stacks.Duality.IsDualizingRingModule`, a finite module that placed in some degree is a dualizing complex.

- `Stacks.Duality.IsDualizingRingModule.tensor_of_isLocalization` (Tag 0A7G on modules): if `S` is a localization of the Noetherian ring `R` (with `S` Noetherian) and `ω` is a dualizing `R`-module, then `S ⊗_R ω` is a dualizing `S`-module. The proof extends the dualizing complex `ω[n]` along the flat map `R → S`, which is the module `S ⊗_R ω` placed in degree `n`.
- `IsDualizingRingModule.tensor_of_bijective`: the same along a bijective ring homomorphism, as a localization at the powers of `1`.
- `Dualizing.exists_surjective_tensor_trans`: for `φ : A → R`, `ψ : R → S` and `χ = ψ ∘ φ`, surjections `R ⊗_A M ↠ N` and `S ⊗_R N ↠ P` give a surjection `S ⊗_A M ↠ P`, through `S ⊗_A M ≅ S ⊗_R (R ⊗_A M)`.
- `Dualizing.exists_isDualizingRingModule_quotient_trans`: for Noetherian `R` and `S`, if some dualizing `R`-module is a quotient of `R ⊗_A M`, and for every dualizing `R`-module `N` some dualizing `S`-module is a quotient of `S ⊗_R N`, then some dualizing `S`-module is a quotient of `S ⊗_A M`.
- `Dualizing.exists_isDualizingRingModule_quotient_of_isLocalization` and `…_of_bijective`: when `ψ` is a localization or bijective, `S ⊗_R N` itself is such a quotient for every dualizing `R`-module `N`.

These are steps toward Tag 0BBV, which the file does not prove.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingRingModuleQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
