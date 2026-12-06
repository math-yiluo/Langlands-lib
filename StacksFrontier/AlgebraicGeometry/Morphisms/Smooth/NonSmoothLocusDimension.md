# A nonempty open avoiding the image of the non-smooth locus

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.NonSmoothLocusDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a field, I a finite index type, and `q : A → 𝔸_k^I` locally of finite presentation. Assume A has Noetherian underlying space and a locally finite-type structure map to k with which q commutes. If the topological Krull dimension of `q.nonSmoothSubscheme` is strictly less than `|I|`, `AlgebraicGeometry.exists_nonempty_opens_preimage_subset_smoothLocus` gives a nonempty open `U ⊆ 𝔸_k^I` with `q⁻¹(U)` contained in the smooth locus. The non-smooth subscheme has Noetherian underlying space and is locally of finite type over k. Its image closure in affine space is proper by the dimension bound, and the complement of that closure is the required U. The bound on the non-smooth subscheme is a hypothesis. The module docstring also lists a restatement as smoothness of the restriction of q over a nonempty open; the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/NonSmoothLocusDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.smooth_restrict_of_topologicalKrullDim_nonSmoothSubscheme_lt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
