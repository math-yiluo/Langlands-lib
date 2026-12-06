# Topological criteria for descending opens

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.DescentTopology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `AlgebraicGeometry.ConnectedComponentSection`, `open_image_eq_of_descent_relation` says that an open subset A of E for an open map p : E → B equals p⁻¹(p(A)) if membership is invariant under a relation containing every pair in a fibre. The relation makes A saturated and openness gives an open image. For a closed map, `exists_open_neighborhood_preimage_subset` gives a neighborhood of y with preimage contained in an open W containing the fibre at y, by taking the complement of p(E ∖ W).

`isCompact_of_isConstructible` gives compactness of constructible subsets in a compact prespectral quasi-separated space by induction using the basis of compact opens. Restricting to a quasi-separated compact open gives `isCompact_inter_compact_open_of_isLocallyConstructible`. `connectedSpace_of_isEmbedding_range_connected` transfers connectedness of the range of an embedding to its source.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/DescentTopology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
