# Reading relative pseudo-coherence on an affine derived presentation

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairDerivedSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring R and an object K of its module derived category, `isPseudoCoherentFrom_mapDerivedCategory_tilde_iff` identifies m-pseudo-coherence with that of the associated derived sheaf on Spec R. For a closed immersion between spectra, the derived pushforward of an associated sheaf corresponds to restriction of scalars. The comparison uses affine pushforward and the ordinary associated-sheaf formula, transported to derived categories.

For a compatible affine pair U⊆f⁻¹(V), assume f is locally of finite type and the restriction of E to U is isomorphic to the associated derived sheaf of K over Γ(X,U). An immersion of the chart into affine space over V gives a surjective polynomial presentation of that section ring. The local pushforward condition for E is then pseudo-coherence of K over the polynomial ring. Independence of the choice of presentation gives `affinePairDerivedTildeComparison`, which identifies the pair condition with relative pseudo-coherence of K over Γ(S,V).

`isPseudoCoherentFromOnAffinePair_iff_derivedSectionsPseudoCoherentOn'` makes the same comparison with unbounded derived sections over U. It explicitly assumes that K is isomorphic to that derived section object, as well as the affine sheaf presentation of the restriction of E to U.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.13 | `isPseudoCoherentFrom_mapDerivedCategory_tilde_iff` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairDerivedSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
