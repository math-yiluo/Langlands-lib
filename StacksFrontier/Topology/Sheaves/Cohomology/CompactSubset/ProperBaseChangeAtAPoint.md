# Invertibility of a descended base-change morphism

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.ProperBaseChangeAtAPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds a criterion for a base-change morphism of bounded below right derived functors to be invertible. Throughout, the categories are abelian, the bounded below homotopy category is written K⁺ and the bounded below derived category D⁺.

## Main results

- `isIso_mapPlus_app_of_components`: let E, H : A ⥤ B be additive functors and τ : E ⟶ H. If τ is an isomorphism at every term Kⁿ (n ∈ ℤ) of a complex K in K⁺(A), then τ applied termwise, `BaseChange.mapPlus τ`, is an isomorphism at K. The termwise map is an isomorphism of complexes, hence of the homotopy category, and the inclusion of K⁺(B) into the homotopy category reflects isomorphisms.
- `isIso_baseChangeDerived`: consider a square of additive functors F : A ⥤ B, G : B ⥤ D, G' : A ⥤ C, F' : C ⥤ D with A, B and C having enough injectives, and a transformation τ : F ⋙ G ⟶ G' ⋙ F'. Let e identify RG on D⁺ with G applied termwise, and assume that the unit of RG' is invertible, so that RG' is G' applied termwise. If τ is an isomorphism at every injective object of A, and F' is right acyclic on G'(I) for every injective I of A, then the descended morphism `BaseChange.derived F F' G G' τ e` from RF ⋙ RG to RG' ⋙ RF' is an isomorphism.

## Proof

Since RF ⋙ RG is a right derived functor of F ⋙ G, `derived` is invertible once the transformation `BaseChange.onHomotopy` it descends is invertible at every bounded below complex K of injectives. At such K that transformation is the composite of e, of τ applied termwise (invertible by the first result), of the unit of RF' at G'(K), invertible because every term of G'(K) is F'-acyclic, and of RF' applied to the unit of RG', invertible by assumption.

## Watch for

The module docstring announces proper base change at a point, Tag 09V5, for a closed separated morphism of ringed spaces with quasi-compact fibre; the file does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/ProperBaseChangeAtAPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 2 are kept. The 30 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
