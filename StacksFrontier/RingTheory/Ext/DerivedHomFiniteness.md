# Finiteness of derived maps from a finite module

Module `StacksFrontier.RingTheory.Ext.DerivedHomFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a Noetherian ring `R`, all in the namespace `StacksDraft.DerivedHomFiniteness`, with modules in a universe `v` independent of that of `R`:

- `module_finite_of_exact`: if `M → N → P` is exact at `N` with `M` and `P` finite, then `N` is finite.
- `finite_hom_obj₂_of_distTriang`: for a distinguished triangle `T` in `D(R)` and an object `X`, if `X ⟶ T.obj₁` and `X ⟶ T.obj₃` are finite `R`-modules, so is `X ⟶ T.obj₂`.
- `finite_homology_truncLE`, `finite_homology_truncGE`: the canonical truncations of an object with finitely generated cohomology have finitely generated cohomology (the second needs no Noetherian hypothesis).

Assuming further `Small.{v} R`:

- `finite_ext_between_finite_modules`: for finite modules `M`, `N` and every `i : ℤ`, the shifted morphisms from `M` to `N` (both in degree `0`) form a finite module; nonnegative degrees are Mathlib's `ModuleCat.finite_ext`, negative ones vanish.
- `finite_hom_single_shift`, `finite_hom_shift_of_isGE_of_isLE`, `finite_hom_shift_of_bounded`: morphisms from a finite module in degree `0` to `X⟦j⟧` form a finite module when `X` is concentrated in one degree, or in a bounded window, with finitely generated cohomology; the bounded case is by induction on the width of the window, splitting off the top degree by a truncation triangle.
- `finite_ext_of_isGE`: the same for `Ext^i` into a bounded-below object with finitely generated cohomology; truncating above degree `i` reduces to the bounded case, since the part above `i` contributes nothing.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Ext/DerivedHomFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
