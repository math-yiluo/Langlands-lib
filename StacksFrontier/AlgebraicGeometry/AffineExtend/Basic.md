# Finite-type extension of submodules on an affine scheme

Module `StacksFrontier.AlgebraicGeometry.AffineExtend.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F` be quasi-coherent on a scheme `X`, `W ⊆ X` an open with quasi-compact inclusion, and `N₀` a submodule of `F` whose restriction to `W` is quasi-coherent. `exists_isQuasicoherent_submodule_restrictTo_eq` gives a quasi-coherent submodule of `F` with the same restriction to `W` as `N₀` ([Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE) for concrete submodules). It extends the restricted subobject and passes back to submodules through the compatibility of the subobject arrow with the inclusion.

If moreover `X` is affine, `W` is quasi-compact, and the restriction of `N₀` to `W` is quasi-coherent and of finite type, `exists_isFiniteType_submodule_restrictTo_eq` gives a quasi-coherent submodule of `F` of finite type on all of `X` with the same restriction to `W`. This is the affine case of [Tag 01PF](https://stacks.math.columbia.edu/tag/01PF) in the form that prescribes the submodule over `W`; the file carries no stacks attribute. The proof takes the quasi-coherent extension `M` above, applies the affine case that makes a finite-type submodule equal to all of `M` over the opens inside `W`, and composes the two inclusions.

Auxiliary results:

- `exists_generatingSections_of_restrict_isFiniteType`: if `M|_W` is of finite type, every point of `W` has an open `Z` of `X` around it on which `M|_Z` has finitely many generating sections.
- `submoduleι`, with the instance `mono_submoduleι`: the inclusion of a concrete submodule, a monomorphism; `toSubobjectIso` and `toSubobjectIso_hom_comp` identify the underlying module of `N.toSubobject` with `N`, compatibly with the inclusions.
- `ofHom_submoduleι`: the sectionwise image of the inclusion of `N` is `N`.
- `restrictTo_eq_of_obj_eq`: submodules with equal sections over every open inside `W` have equal restrictions to `W`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineExtend/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
