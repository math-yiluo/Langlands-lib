# Resolving upper truncations by extensions by zero

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ResolutionBySumsOfExtensionsByZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a small ringed site with weak abelian-group sheafification and the local-bijection condition, `IsSumOfExtensionByZeroStructureSheaves` means being isomorphic to a direct sum of extensions by zero of the structure modules of slices. This property contains the zero module, is closed under binary biproducts and isomorphisms, and supplies an epimorphism onto every module sheaf.

The file also records that these module sheaves form an abelian category (`instAbelian`) with exact sequential colimits (`instHasExactColimitsOfShapeNat`), and defines the transition `truncationTransition G n : τ≤n+1 G ⟶ τ≤n+2 G` as the inverse of the inclusion τ≤n+2(τ≤n+1 G) ⟶ τ≤n+1 G, invertible because τ≤n+1 G is strictly ≤ n+2, followed by τ≤n+2 applied to the inclusion τ≤n+1 G ⟶ G; it commutes with the inclusions into G.

The theorem `exists_resolutionByDirectSumsExtensionsByZero` constructs, for any cochain complex G, a `ResolutionByDirectSumsExtensionsByZero R G`: a compatible sequence of bounded-above resolutions of the upper truncations τ≤n+1 G (index n carries the bound n + 1), commuting with these transitions. The vertical maps are termwise epimorphisms and quasi-isomorphisms; the transitions are termwise split monomorphisms. Both the terms and the termwise cokernels of the transitions have the stated direct-sum form. The colimit maps to G by a quasi-isomorphism. The ladder comes from `CochainComplex.exists_sequence_quasiIso_truncLE`, applied to the property above; the colimit comparison is a quasi-isomorphism because homology commutes with sequential colimits and, in each fixed degree, the maps to G become isomorphisms on homology from some index on. This is the resolution statement described in Tag 077J.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ResolutionBySumsOfExtensionsByZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
