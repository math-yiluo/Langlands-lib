# Density on fibres near the generic point

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.DenseFibreShrinking`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Y` be locally of finite type and quasi-compact, with `Y` irreducible and generic point `η`. If an open `U ⊆ X` has dense inverse image in the scheme fibre over `η`, `AlgebraicGeometry.exists_open_dense_fiber_preimage` gives a nonempty open `V ⊆ Y` such that `U` has dense inverse image in the fibre over every `y ∈ V`. Surjectivity of `f` is not a hypothesis.

The proof applies the shrinking theorem for nowhere dense traces to the closed complement of `U`. For an open subset `W`, `AlgebraicGeometry.isNowhereDense_compl_iff` says that `Wᶜ` is nowhere dense exactly when `W` is dense: the interior of the closed complement is the complement of the closure of `W`.

Stacks Project, Tag 054X, in open-complement form.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/DenseFibreShrinking.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
