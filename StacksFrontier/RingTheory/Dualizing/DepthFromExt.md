# Depth from negative Ext into a normalized dualizing complex

Module `StacksFrontier.RingTheory.Dualizing.DepthFromExt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite nonzero module M over a Noetherian local ring and normalized dualizing complex ω, `depth_eq_least_nonzero_negative_ext` proves that depth is the least natural number δ for which Ext⁻ᵟ(M,ω) is nonzero.

The proof starts at depth zero, where an embedding of the residue field into M supplies a nonzero map into the injective hull of the residue field. In positive depth it takes a regular element of the maximal ideal and uses the Ext long exact sequence of multiplication by that element. The quotient has depth one less, and finiteness and Nakayama control when the resulting Ext modules vanish.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A7U](https://stacks.math.columbia.edu/tag/0A7U) | `depth_eq_least_nonzero_negative_ext` | depth_from_ext |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DepthFromExt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
