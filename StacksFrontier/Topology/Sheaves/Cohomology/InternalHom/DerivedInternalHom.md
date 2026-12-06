# Derived internal Hom and derived tensor product on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves on the opens of X, `WEqualsLocallyBijective`, an additive tensor product of 𝒪_X-modules and total tensor complexes for all pairs of complexes; all in one universe u, with the derived category of the local instance `HasDerivedCategory.standard`. The file reads off the ringed-site constructions on the site of opens `ringedSite Rc` in the language of 𝒪_X-modules (`StructureSheafModules Rc`).

- `derivedSheafHom`: the bifunctor RSheafHom(−, −) on D(𝒪_X), contravariant in the first variable, obtained by localizing the internal Hom complex into a K-injective resolution.
- `derivedTensor`: the derived tensor product − ⊗^L −.
- `derivedSheafHomComparison`: for complexes A and I with I K-injective, RSheafHom(A, I) is isomorphic to the class of the internal Hom complex SheafHom•(A, I).
- `derivedInternalHom`: `derivedSheafHom` with this comparison and its naturality, as a `RingedSite.DerivedInternalHom` datum.
- `derivedSheafHomMap` and `derivedTensorMap`: the maps RSheafHom(A, B) → RSheafHom(A', B') and A ⊗^L B → A' ⊗^L B' induced by morphisms in both variables.
- `derivedSheafHomTensorEquiv` (Tag 08DI): the isomorphism of abelian groups Hom(K, RSheafHom(L, M)) ≃+ Hom(K ⊗^L L, M), which is `RingedSite.derivedCurryHomEquiv` on the site of opens.

Every declaration is the corresponding ringed-site term; nothing is proved in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08DI](https://stacks.math.columbia.edu/tag/08DI) | `derivedSheafHomTensorEquiv` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
