# Tor amplitude and bounded flat representatives

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.BoundedFlatRepresentative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules live in one universe, with a chosen model of D(𝒪_X) in an arbitrary universe. Tor amplitude in [a, b] is the predicate `Stacks.Cohomology.TorAmplitude.HasTorAmplitude`: Hⁱ(E ⊗^L F) = 0 for every 𝒪_X-module F and every i outside [a, b].

## Main results

- `hasTorAmplitude_iff_exists_flat_representative` (Tag 08CI): for a ≤ b, an object E of D(𝒪_X) has Tor amplitude in [a, b] if and only if E is isomorphic to the image of a complex K of flat 𝒪_X-modules with Kⁱ = 0 for i outside [a, b].
- `exists_flat_representative_of_hasTorAmplitude`: the direction from Tor amplitude to the representative. The converse direction is quoted from `Stacks.TorAmplitude.FlatRepresentative.hasTorAmplitude_of_flat_representative`.
- `isZero_homology_of_hasTorAmplitude`: an object with Tor amplitude in [a, b] has Hⁱ(E) = 0 for i outside [a, b].

## Auxiliary statements

- `structureSheafModule X`: 𝒪_X as a module over itself, the unit for the tensor product.
- `tensorStructureSheafIso`: the functor M ↦ M ⊗ 𝒪_X is isomorphic to the identity (the right unitor).
- `isFlat_of_iso`, `isFlat_structureSheafModule`, `isFlat_kernel_id_structureSheafModule`: flatness passes along isomorphisms, 𝒪_X is flat, and the kernel of the identity of 𝒪_X (a zero module) is flat.
- `kFlat_single_structureSheafModule`: 𝒪_X placed in degree 0 is K-flat, in the library's sense that tensoring with it keeps acyclic complexes acyclic.
- `derivedTensorUnitIsoOfKFlat` and `derivedTensorUnitIso`: E ⊗^L 𝒪_X[0] ≅ E, first for the image of a K-flat complex, then for every object of D(𝒪_X), using a K-flat resolution.

## Proof of the main direction

Taking F = 𝒪_X, the isomorphism E ⊗^L 𝒪_X[0] ≅ E shows that E has cohomology only in [a, b]. So E is the image of a complex that vanishes above b; it is resolved by a complex P of flat modules that still vanishes above b, since every module is a quotient of a flat module. The truncation τ_{≥a}P is the representative: its terms above a are those of P, its term in degree a is the cokernel of d^{a-1}, which is flat by `FlatCokernel.isFlat_cokernel_of_hasTorAmplitude` (Tag 08CH), and its terms below a are zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CI](https://stacks.math.columbia.edu/tag/08CI) | `hasTorAmplitude_iff_exists_flat_representative` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 4.1.9 | `hasTorAmplitude_iff_exists_flat_representative` | (i), (iii) |
| SGA | 6 I 5.1 | `hasTorAmplitude_iff_exists_flat_representative` | ringed space case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BoundedFlatRepresentative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
