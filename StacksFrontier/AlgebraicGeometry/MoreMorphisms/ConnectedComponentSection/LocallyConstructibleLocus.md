# Local constructibility from a clopen shrinking hypothesis

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.LocallyConstructibleLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `ClopenLocusAfterShrinking` expresses an input on finite-type sectioned morphisms: for every point y of the base there is a nonempty open V of the closure of y such that the locus selected by the section is open and closed in the inverse image of V. Assuming this input, `isLocallyConstructible_locus_of_clopenLocus` proves local constructibility of the selected locus for finite-presentation sectioned morphisms: Tag 055P, granted the conclusion of Tag 055N that `ClopenLocusAfterShrinking` states.

When the source is a Noetherian space, the input applied at the image of the generic point of an irreducible closed subset Z of the source makes the locus clopen in a nonempty open part of Z; as Z is irreducible, the locus either contains a nonempty open of Z or is not dense in Z, and this dichotomy on every such Z gives constructibility. Over an affine base, the sectioned datum is modeled at a Noetherian stage and its locus is obtained by base change. Locality on the base gives the result in general. The clopen shrinking input is not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/LocallyConstructibleLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
