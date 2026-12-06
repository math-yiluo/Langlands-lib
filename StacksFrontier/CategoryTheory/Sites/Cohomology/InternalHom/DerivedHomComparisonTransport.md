# Transporting model comparisons for derived internal Hom

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomComparisonTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X` (`RingedSite.{u, u, u}`) with structure sheaf `O` and complexes `N`, `C` of `O`-modules, the derived internal Hom `RHom(QN, QC)` is identified with the class of `Hom(N, I(C))`, where `I(C)` is the chosen K-injective resolution (`derivedSheafHomResolutionComparison`); for a K-injective target `J` it is also identified with the class of `Hom(N, J)` (`derivedSheafHomComparison`).

- `Q_map_homMap_augmentation_comp_comparison`: for any morphism `q : C ⟶ J` with `J` K-injective, entering through the map induced by the augmentation `C ⟶ I(C)`, then the inverse resolution comparison, the map induced by `Q(q)` and the comparison for `J`, gives the class of `homMap X (𝟙 N) q`. No quasi-isomorphism hypothesis on `q` is needed.
- `Q_map_homMap_congr_of_isKInjective`: hence the class of `homMap X (𝟙 N) q` depends only on `Q(q)`.
- `derivedSheafHomObjectsModelIso_comparison_naturality_right` and `derivedSheafHomObjectsModelIso_comparison_naturality_source`: the identification of `RHom(M, L)` with the class of `Hom(N, I)`, for a K-injective `I` representing `L` and any `N` representing `M`, is natural in a morphism of representatives compatible with the representing isomorphisms (`I ⟶ I'` with both K-injective, resp. `N₁ ⟶ N`). `derivedSheafHomBifunctor_map_op_comp` is the bookkeeping for the source variable.

The first result uses only the strict naturality square of the augmentation, the functoriality `homMap_comp` and the naturality of the resolution comparison; no chain homotopies enter.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomComparisonTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
