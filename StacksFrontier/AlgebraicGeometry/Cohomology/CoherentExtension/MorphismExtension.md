# Extending a morphism from a coherent submodule

Module `StacksFrontier.AlgebraicGeometry.Cohomology.CoherentExtension.MorphismExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be Noetherian, `F` coherent and `G` quasi-coherent. Given a morphism `φ : F|_U → G|_U` on an open `U`, `exists_coherent_submodule_extension_of_isNoetherian` (Tag 0FD0 on a Noetherian scheme) gives a coherent `F′`, a monomorphism `i : F′ → F` whose restriction to `U` is an isomorphism `e`, and `φ′ : F′ → G` with `e.hom ≫ φ` equal to the restriction of `φ′`.

The graph `graphHom` of `φ`, `x ↦ (x, φ x)`, is a monomorphism into the restriction of `F ⊞ G`, and the first projection is an isomorphism on its subobject (`isIso_graphSubobject_arrow_comp_fst`). This subobject is quasi-coherent of finite type, and it is extended over `X` to a finite-type quasi-coherent subobject `Q` of `F ⊞ G`, which is coherent; its first projection `Q → F` is an isomorphism over `U`. The separation theorem `exists_coherent_submodule_of_isIso_restrict` then says: for coherent `K` and `F` and `p : K → F` invertible over `U`, some coherent submodule `P` of `K` with inclusion invertible over `U` makes `P → K → F` a monomorphism. Here `P` is `ℐᵐK` for the ideal sheaf `ℐ` of the closed complement of `U`. The sectionwise kernel of `p` is supported in that complement, so a power of `ℐ` kills it (Tag 01Y9), and `exists_idealPow_smul_inf_eq_bot` (Artin–Rees) separates it from a higher power. The second projection supplies `φ′`.

The supporting lemmas are `mono_of_val_app_injective`, `closedIdeal_compl_ideal_eq_top` (`ℐ` is the unit ideal on affine opens inside `U`), `isIso_restrictFunctor_map_submodule_ι` and `idealPowSmul_obj_eq_top`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/MorphismExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
