# Dimension bounds on a non-smooth locus from its closed points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.NonSmoothLocusFibreDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a surjective linear map between vector spaces over a field with finite-dimensional source, `LinearMap.finrank_ker_add_finrank_eq_of_surjective` and `LinearMap.finrank_ker_eq_sub_of_surjective` give rank–nullity and the dimension of the kernel by subtraction, using that the range is the whole target.

Let `q : A → B` be locally of finite presentation, and let `A, X` be locally of finite type over k. Write `Σ` for the non-smooth subscheme of q, and take `p : Σ → X` over k. If `r ≥ 1` and the sum of the local dimension of the fibre at each closed `z ∈ Σ` and the local dimension of X at `p(z)` is at most `r − 1`, `AlgebraicGeometry.topologicalKrullDim_nonSmoothSubscheme_lt_of_closedPoints` gives `dim Σ < r`, by `topologicalKrullDim_le_of_isClosed_singleton_fiber_add_target` applied to Σ with its structure map over k.

If q maps over k to `𝔸_k^ι` with `ι` finite of cardinality r and A has Noetherian underlying space, `AlgebraicGeometry.exists_nonempty_opens_preimage_subset_smoothLocus_of_closedPoints` combines this with `exists_nonempty_opens_preimage_subset_smoothLocus` to give a nonempty open of `𝔸_k^ι` whose inverse image lies in the smooth locus. The bound is on the sum at closed points; there is no separate uniform bound on either summand. The module docstring also lists versions with separate bounds on the fibres and on X; the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/NonSmoothLocusFibreDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_nonempty_opens_preimage_subset_smoothLocus_of_fiber_le`, `AlgebraicGeometry.topologicalKrullDim_lt_of_fiber_le_of_target_le`, `AlgebraicGeometry.topologicalKrullDim_nonSmoothSubscheme_lt_of_fiber_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
