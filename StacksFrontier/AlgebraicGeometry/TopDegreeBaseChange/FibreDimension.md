# Fibre dimension bounds near a point

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.FibreDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A bound on the dimension of one fibre of a closed morphism locally of finite type extends to all fibres over an affine neighbourhood of the target point. The file uses this to reduce local higher direct image vanishing for proper morphisms to a vanishing statement over affine bases with bounded fibres.

- `exists_isOpen_forall_topologicalKrullDim_fiber_le` assumes `f : X ⟶ Y` locally of finite type with `IsClosedMap f.base` and one fibre over `y` of dimension at most `d : ℕ`. It gives an open neighbourhood of `y` on which every fibre has dimension at most `d`. `exists_isAffineOpen_forall_topologicalKrullDim_fiber_le` gives an affine such neighbourhood.
- `topologicalKrullDim_fiber_morphismRestrict_le` transfers a fibre dimension bound on an open `V` to the restricted morphism.
- `exists_isAffineOpen_vanishing_of_affine_base` assumes `f` proper and the fibre at `y` of dimension at most `d`. With affine vanishing supplied, it finds an affine neighbourhood `V` for which the preimage and `V` are quasi-compact and quasi-separated, and the higher direct images of every quasi-coherent module under the restricted morphism vanish in integer degrees greater than `d`.

For the neighbourhood result, the closed locus in the source where the local fibre dimension exceeds `d` has closed image avoiding `y`, and the proof chooses an affine open in its complement. Invariance of local fibre dimension in the cartesian restriction square and the supremum formula for fibre dimension give the bound for the restriction.

This covers the reduction in part (2) of Tag 0E7D. The substantive affine vanishing theorem is the hypothesis `hvan`. It asserts vanishing above `d` for all quasi-coherent modules under any proper morphism to an affine scheme whose fibres all have dimension at most `d`. Vanishing is expressed as `IsZero` for `rightDerivedPlus` of the module pushforward.

References include Tag 02FZ for openness, Tag 02FY (1) for the fibre calculation and Tag 0E7D (2) for the reduction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/FibreDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
