# Tor amplitude in distinguished triangles, abstractly

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.Triangles`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒜 be an abelian category with a derived category D(𝒜), and `derTensor` a family of triangulated endofunctors of D(𝒜), one for each F ∈ 𝒜, standing for – ⊗^L F. `TorAmplitude.HasTorAmplitude derTensor E a b` says that Hⁱ(`derTensor F` E) = 0 for every F and every i with i < a or b < i.

For a distinguished triangle K → L → M → K[1] in D(𝒜):

- `hasTorAmplitude_obj₂` (Tag 08CJ (2)): if K and M have Tor amplitude in [a, b], so has L.
- `hasTorAmplitude_obj₁` (Tag 08CJ (3)): if L has Tor amplitude in [a + 1, b + 1] and M in [a, b], then K has Tor amplitude in [a + 1, b + 1].

Both follow from the long exact cohomology sequence of the triangle's image under `derTensor F`.

No hypothesis a ≤ b is taken, although the comment at the head of the file assumes it; that comment also states clause (1) of Tag 08CJ, which the file does not prove.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CJ](https://stacks.math.columbia.edu/tag/08CJ) | `hasTorAmplitude_obj₂` | (2) |
| [08CJ](https://stacks.math.columbia.edu/tag/08CJ) | `hasTorAmplitude_obj₁` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.3 | `hasTorAmplitude_obj₂` | partial |
| SGA | 6 III 3.2 | `hasTorAmplitude_obj₂` | Triangulatedness clause |
| SGA | 6 I 5.3 | `hasTorAmplitude_obj₁` | partial |
| SGA | 6 III 3.2 | `hasTorAmplitude_obj₁` | Triangulatedness clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/Triangles.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `TorAmplitude.hasTorAmplitude_obj₃`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
