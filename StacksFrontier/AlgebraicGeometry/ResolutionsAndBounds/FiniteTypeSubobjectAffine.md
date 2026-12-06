# Finite-type approximation inside a quasi-coherent module on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjectAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The affine case of the argument of Stacks Tag 01PF: on an affine scheme, a quasi-coherent module `H` that is of finite type on a quasi-compact open `U` has a quasi-coherent subobject of finite type that agrees with `H` on `U`.

- `exists_fg_forall_exists_pow_smul_mem`: if the localization `N_a` of an `R`-module `N` is a finite `R_a`-module, then `N` has a finitely generated submodule `P` with `a ^ k • y ∈ P` for every `y ∈ N` and some `k`. Representatives of finitely many generators of `N_a` are taken in `N`, with denominators cleared.
- `module_finite_localizedModule_of_isFiniteType`: if `M̃` is of finite type on an open containing `D(a)`, then `M_a` is a finite `R_a`-module.
- `surjective_app_of_eq_basicOpen`: for `φ : K ⟶ H` with `H` quasi-coherent on `Spec R` and standard opens `D(b) ≤ D(c)`, if every global section of `H` has a power of `c` times it in the image of `φ` on global sections, then `φ` is surjective on sections over `D(b)`.
- `isIso_restrictFunctor_map_of_pow_smul_mem_range`: a monomorphism `φ : K ⟶ H`, `H` quasi-coherent, satisfying this condition for each `a i` of a family of standard opens covering `U`, restricts to an isomorphism over `U`; the proof checks local surjectivity with the previous criterion, and `mono_restrictFunctor_map` (restriction along an open immersion preserves monomorphisms) supplies injectivity.
- `exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_spec`: for `H` quasi-coherent on `Spec R` and `U` quasi-compact with `H|_U` of finite type, there is a subobject `K` of `H`, quasi-coherent and of finite type, whose inclusion restricts to an isomorphism over `U`. Finitely many standard opens `D(a i) ≤ U` cover `U` (`exists_finite_basicOpen_cover_of_isCompact'`); the finitely generated submodules of `Γ(H, ⊤)` given by the first item for each `a i` are added, and `K` is the image of the associated sheaf.
- `exists_finiteTypeQuasicoherentSubobject_isIso_restrict_of_isAffine`: the same statement on an affine scheme `Z`, transported along `Z.isoSpec`.

The file also cites Stacks Tag 01PB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteTypeSubobjectAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
