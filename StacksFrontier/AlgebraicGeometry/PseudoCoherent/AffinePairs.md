# The affine-pair condition for relative pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f locally of finite type, `IsPseudoCoherentFromOnAffinePair` is the condition that the restriction of a derived module sheaf to an affine U over an affine V admits a closed immersion i : U → 𝔸ⁿ_V over V, through which f restricted to U factors (`i ≫ (structure map) = f.resLE V U hUV`), with m-pseudo-coherent derived pushforward. `isPseudoCoherentFrom_of_forall_affinePair` obtains relative m-pseudo-coherence if this holds on every pair: choose all affine opens of the base and all affine opens contained in their preimages as the required covers.

`AffinePairComparison` names the equivalence between the global condition and these local tests. `AffinePairStructureSheafComparison` names the criterion relating the structure-sheaf test on a given pair to relative pseudo-coherence of the section ring in degree zero. `relativeStructureSheafComparison_of_affinePair` derives `RelativeStructureSheafComparison f` by composing these two comparisons for the structure sheaf, taking both as hypotheses (`AffinePairComparison` for every m).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
