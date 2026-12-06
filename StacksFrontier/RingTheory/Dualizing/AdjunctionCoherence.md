# Left-unit coherence for derived tensor

Module `StacksFrontier.RingTheory.Dualizing.AdjunctionCoherence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a derived tensor–Hom adjunction `d` over a commutative ring `R`, a candidate tensor unit `1` and a candidate left unitor `λ_K : 1 ⊗ K ≅ K`, `DerivedHomAdjunction.IsUnitorNatural` is naturality of `λ` in `K`, and `DerivedHomAdjunction.IsUnitorTriangleAt` says that the associator `(1 ⊗ K) ⊗ X ≅ 1 ⊗ (K ⊗ X)` followed by `λ_{K⊗X}` equals `λ_K ⊗ 1_X`. `isUnitorTriangleAt_of_iso` transports the triangle along isomorphisms in `K` and `X`, using naturality.

For the canonical model-level adjunction `derivedHomAdjunction` (modules in the universe of `R`), `derivedHomAdjunction_isUnitorNatural` is the model's own naturality, and `derivedHomAdjunction_unitorTriangle` proves the triangle at all objects: `exists_kFlat_representative` replaces both objects by K-flat complexes, where the triangle is the chain-level identity `leftUnitor_tensor_hom` carried through the K-flat tensor comparisons.

`transportUnitorLeft` and `transportUnitorLeft_natural` carry a unitor and its naturality along an additive equivalence of derived categories. Applied to the lifted model over `ULift R` and `derivedScalarEquivalence`, they give the unit `derivedTensorUnit`, the unitor `derivedTensorUnitLeft` of `derivedHomAdjunctionOverRing`, and its naturality `derivedTensorUnitLeft_natural`. The triangle is proved only for the canonical model.

The module docstring also announces the braiding hexagon, the triangle for `derivedHomAdjunctionOverRing`, transport of both identities, `TransportIso` and the scalar bridge; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 17 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
