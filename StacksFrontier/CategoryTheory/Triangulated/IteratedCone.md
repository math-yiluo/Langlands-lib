# Triangulated closure under iterated cones

Module `StacksFrontier.CategoryTheory.Triangulated.IteratedCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `P` be a property of objects of a pretriangulated category that is closed under isomorphisms and under extensions (`IsTriangulatedClosed₂`: the middle object of a distinguished triangle with outer objects in `P` is in `P`). By `prop_of_triangleChain`, if for every `i < N` there is a distinguished triangle `Y i ⟶ Y (i + 1) ⟶ B i ⟶ (Y i)⟦1⟧`, and `Y 0` and all these `B i` satisfy `P`, then `Y N` satisfies `P`; the proof is induction on `N`, and no shift stability is used. `prop_of_isZero_triangleChain` assumes instead that `P` contains a zero object and `Y 0` is zero. `prop_of_isZero_of_stupidFiltration` reindexes this for triangles `U p ⟶ U (p - 1) ⟶ B p ⟶ (U p)⟦1⟧`, `1 ≤ p ≤ M`, with `U M` zero, and concludes `P (U 0)`; this is the shape the stupid filtration of a bounded acyclic complex produces. The instance `isStableUnderShiftBy_retractClosure` says that the retract closure of a property stable under a shift is stable under it.

For an object `E` of a triangulated category with finite biproducts, `genProp E` is the subcategory `gen E` of `StacksFrontier.CategoryTheory.Triangulated.Generators` as a property of objects. By `mem_smd_iff_exists_retract`, in a pretriangulated category a direct summand of an object of a class is the same as a retract of one, since a distinguished triangle on a split monomorphism splits. With this, each `genN E n` is identified with the retract closure of an iterated extension product of `add (shiftCat E)`, and Mathlib's closure results give the instances: `gen E` is stable under retracts and under all shifts, closed under extensions, and a triangulated subcategory (`isStableUnderRetracts_genProp`, `isStableUnderShift_genProp`, `isTriangulatedClosed₂_genProp`, `isTriangulated_genProp`). Consequences are `mem_gen_of_iso`, `shift_mem_gen_of_mem`, `mem_gen₂_of_distTriang` (the middle object of a distinguished triangle is in `gen E` when the outer ones are) and `mem_gen_of_isZero_of_stupidFiltration`.

The module docstring also lists two forms of the tower statement for `gen E`, for an arbitrary or a zero bottom object, that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/IteratedCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 23 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isStableUnderShift_retractClosure`, `Stacks.TriangulatedGenerators.mem_gen_of_isZero_triangleChain`, `Stacks.TriangulatedGenerators.mem_gen_of_triangleChain`, `Stacks.TriangulatedGenerators.mem_gen₁_of_distTriang`, `Stacks.TriangulatedGenerators.mem_gen₃_of_distTriang`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
