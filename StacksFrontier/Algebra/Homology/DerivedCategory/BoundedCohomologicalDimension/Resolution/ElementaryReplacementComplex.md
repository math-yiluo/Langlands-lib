# The complex and acyclic quotient of an elementary replacement

Module `StacksFrontier.Algebra.Homology.DerivedCategory.BoundedCohomologicalDimension.Resolution.ElementaryReplacementComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category, the structure `Stacks.BoundedCohomologicalDimension` gives the assumptions on a function d from objects to extended natural numbers: each object embeds into one of d-value zero; the value on a binary biproduct is bounded by the maximum; and for 0 → X₁ → X₂ → X₃ → 0 it bounds d(X₃) by max(d(X₁)−1,d(X₂)). The condition `TendsToNegInfty` for a cochain complex says that for every integer bound N, sufficiently low degrees n have finite d(Kⁿ) and n+d(Kⁿ)≤N. The structure `ElemReplBuild` records the data of an elementary replacement along ι : Kⁿ ⟶ M: a complex K′ with K′ⁿ = M and the same d-values away from n and n+1, a map K ⟶ K′, and a short exact sequence 0 → Kⁿ → M ⊕ Kⁿ⁺¹ → K′ⁿ⁺¹ → 0.

## Elementary complexes

For a map ι : Kⁿ ⟶ M, `ElemReplConstruction.Kp` replaces Kⁿ by M and Kⁿ⁺¹ by the cokernel of Kⁿ ⟶ M ⊕ Kⁿ⁺¹, with components ι and the old differential. The other objects are unchanged. Differentials are built from the old ones and the cokernel universal property, and `ElemReplConstruction.fmap` gives the comparison K ⟶ K′.

The complex `ElemReplConstruction.Qcomplex` has coker(ι) in degrees n and n+1, joined by minus the identity, and zero elsewhere. The map `ElemReplConstruction.pmap` gives the quotient comparison. When ι is mono, the resulting sequence is short exact in each degree. This follows at n+1 by the cokernel universal property and the monomorphism of the old degree-(n+1) term into the replacement. The quotient complex is acyclic (`ElemReplConstruction.Q_acyclic`) because its only nonzero differential is an isomorphism. That `fmap` is a quasi-isomorphism is concluded from these facts in another file (`elemReplBuild_quasiIso`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimension/Resolution/ElementaryReplacementComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 69 declarations of the source file 68 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.BoundedCohomologicalDimension.dimShift`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
