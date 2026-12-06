# Spectrum of a ring isomorphism and transport of Proj charts

Module `StacksFrontier.AlgebraicGeometry.SegreProdIso.AwayGeom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring isomorphism `e : S ≃+* T` of commutative rings, `specIsoOfRingEquiv e : Spec T ≅ Spec S` is the scheme isomorphism whose `hom` is `Spec.map e` and whose `inv` is `Spec.map e.symm` by definition (`specIsoOfRingEquiv_hom`, `specIsoOfRingEquiv_inv`); the two composites are identities by functoriality of `Spec.map`.

For equal elements `f = g` of an ℕ-graded ring `𝒜`, `basicOpenToSpec_awayCongr` shows that `Proj.basicOpenToSpec 𝒜 g : D₊(g) ⟶ Spec A_{(g)}` followed by `Spec` of `awayCongr 𝒜 h : A_{(f)} ≃+* A_{(g)}` equals the transport `D₊(g) ≅ D₊(f)` along the equality of opens followed by `Proj.basicOpenToSpec 𝒜 f`. The proof substitutes the equality, after which both sides are the identity transport.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreProdIso/AwayGeom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
