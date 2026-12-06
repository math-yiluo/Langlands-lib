# Tensor flips and quasi-isomorphisms in a larger universe

Module `StacksFrontier.Homology.Tor.DerivedTensorLargeUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ℤ-indexed cochain complexes of modules in a universe `max u v` over a commutative ring `R` in universe `u`, the tensor flip on bicomplexes induces a natural isomorphism of total tensors. In `CochainComplex.DerivedTensor`, `tensorBicomplexFlipIso` applies the symmetry of the module tensor product in each bidegree; `tensorFlipIso` composes its totalization with the signed flip of total complexes to identify left and right tensoring by a fixed complex, and `tensorFlipIso_naturality` gives naturality in the varying complex.

If the fixed factor is K-flat (`CochainComplex.StacksKFlat`), tensoring on the right (`quasiIso_tright_map`) or on the left (`quasiIso_tleft_map_of_kFlat`) carries quasi-isomorphisms to quasi-isomorphisms. `quasiIso_tleftCochain_map`: a quasi-isomorphism between K-flat complexes remains a quasi-isomorphism when tensored on the left by an arbitrary complex.

The right-tensor result is transported from the homotopy category, and the flip gives the left one. For an arbitrary fixed factor, the proof replaces it by a K-flat resolution and compares the two tensor maps by the naturality square.

These are statements on complexes. The module docstring also announces the derived tensor product on the derived category, its compatibility with shifts, its exactness and its independence of the resolution, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [064L](https://stacks.math.columbia.edu/tag/064L) | `quasiIso_tleftCochain_map` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedTensorLargeUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
