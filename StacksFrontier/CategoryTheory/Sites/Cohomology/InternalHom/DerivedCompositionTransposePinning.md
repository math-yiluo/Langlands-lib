# Derived internal-Hom composition and the double contraction

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedCompositionTransposePinning`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For complexes `K`, `L`, `M` of `O`-modules on a ringed site (with sheafification of abelian sheaves satisfying `WEqualsLocallyBijective`, additivity of the sheaf tensor product in each variable and existence of all total tensor complexes), the canonical derived tensor product and the derived internal Hom `derivedInternalHomOfBifunctor X`, `homComplexDerivedComposition_eq_curryHomEquiv_doubleContraction` proves that `homComplexDerivedComposition` equals `toTensor` followed by the class of the `curryHomEquiv`-transpose of `doubleContraction X K L M`. The proof unfolds the definition and uses `curryHomEquiv_doubleContraction`, which identifies the composition map of internal Hom complexes with that transpose.

`strictlyPerfectHomComparison_composition_doubleContraction` compares this with derived composition `derivedSheafHomComposition`: precomposed with `derivedTensorMap` of the comparisons `strictlyPerfectHomComparison` at `(L, M)` and `(K, L)`, derived composition equals `toTensor`, then the class of the transpose of the double contraction, then the comparison at `(K, M)`. It follows from `strictlyPerfectHomComparison_composition` and the first theorem. No K-flatness or K-injectivity is assumed; the equality does not assert that the comparisons are invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionTransposePinning.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
