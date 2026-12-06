# Bounded simple objects over a field

Module `StacksFrontier.RingTheory.Dualizing.OverField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two results on the derived category of `ModuleCat.{max v u} k` for a field `k`.

- `Dualizing.iso_coproduct_homology_field`: an object `M` with `M.IsGE a` and `M.IsLE b` is isomorphic to the coproduct, over `n` in `Set.Icc a b`, of its cohomology modules `Hⁿ(M)` placed in degree `n`.
- `Dualizing.simple_bounded_iso_shift_field`: if such an `M` is moreover simple, then `M` is isomorphic to a shift `k⟦m⟧` of the one-dimensional module `ULift k` placed in degree zero.

The first applies a general splitting criterion (`DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero`), whose `Ext¹` vanishing holds because every module over a field is projective, and rewrites the finite biproduct as a coproduct. For the second, some coprojection of the coproduct is nonzero and split mono, hence an isomorphism by simplicity; the surviving cohomology module is then simple, hence of dimension one, and the shift isomorphisms of the single functors finish.

The module docstring explains how these results feed into Stacks, Tag 0A7L for dualizing complexes; that consequence is not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/OverField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
