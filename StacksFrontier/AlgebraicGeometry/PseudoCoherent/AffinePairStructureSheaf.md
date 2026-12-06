# Affine-pair pseudo-coherence for the structure sheaf

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a locally finite type map f and a compatible pair of affine opens U⊆f⁻¹(V). The affine-space comparison `isoSpecFinOfIso` identifies finite affine space over a spectrum with the spectrum of the finite polynomial ring, compatibly with the structure map. Under this identification, a closed immersion of U into affine space over V through which the restriction of f to U factors is induced by a surjective Γ(S,V)-algebra map from a polynomial ring to Γ(X,U).

`isPseudoCoherentFromAfterPushforward_restrictUnit_iff` reads the pushforward test on the structure sheaf as m-pseudo-coherence of Γ(X,U), placed in degree zero, as a module over this polynomial ring. This uses the affine sheaf comparison and transport under the spectrum isomorphisms.

`affinePairStructureSheafComparison` then identifies the local geometric condition for the structure sheaf with relative m-pseudo-coherence of the section-ring map on each pair: the latter is independent of the chosen surjective polynomial presentation. This establishes the per-pair structure-sheaf comparison, not the whole-scheme comparison on its own.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 13.3.1 | `isoSpecFinOfIso` | special case |
| EGA | IV 2.4.7 | `isoSpecFinOfIso` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
