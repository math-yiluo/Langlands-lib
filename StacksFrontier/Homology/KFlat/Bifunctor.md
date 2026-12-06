# K-flatness relative to an additive bifunctor

Module `StacksFrontier.Homology.KFlat.Bifunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A ⥤ B ⥤ D` be additive in each variable, with `D` abelian and all total complexes `totalComplex F K₁ K₂ = Tot F(K₁, K₂)` of cochain complexes defined. `KFlat F K` says that `Tot F(G, K)` is acyclic for every acyclic `G`.

With `A` and `B` preadditive and `B` having a zero object and binary biproducts, `kFlat_obj₂_of_distTriang` and `kFlat_obj₃_of_distTriang` show that in a distinguished triangle of the homotopy category `K(B)` with vertices `K₁, K₂, K₃` (given as complexes), the second vertex is K-flat if the first and third are, and the third if the first and second are. For each acyclic `G` the functor `Tot F(G, -)` on `K(B)` sends the triangle to a distinguished triangle (`bifunctorPhi_mapTriangle_distinguished`, from Tag 0G6E), K-flatness of a vertex is membership of its image in the acyclic subcategory (`mem_subcategoryAcyclic_bifunctorPhi_iff`), and that subcategory is triangulated.

`quasiIso_iff_acyclic_mappingCone`: in an abelian category a morphism of cochain complexes is a quasi-isomorphism if and only if its mapping cone is acyclic. With `A` abelian, `acyclic_mappingCone_of_kFlat` shows that for K-flat `K` the map `Tot F(f, K)` has acyclic mapping cone when `f` does, since its cone is isomorphic to `Tot F(Cone f, K)`; hence `quasiIso_of_kFlat`: `Tot F(-, K)` sends quasi-isomorphisms to quasi-isomorphisms.

The module docstring also lists the implication for the first vertex of a triangle; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.3.1 | `totalComplex` | special case |
| SGA | 4 XVII 1.1.6 | `totalComplex` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/Bifunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.KFlatBifunctor.kFlat_obj₁_of_distTriang`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
