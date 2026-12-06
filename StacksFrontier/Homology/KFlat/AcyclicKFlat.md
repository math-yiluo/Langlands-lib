# Totalizing against an acyclic K-flat complex

Module `StacksFrontier.Homology.KFlat.AcyclicKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HomologicalComplex.acyclic_iff_of_quasiIso`: for a quasi-isomorphism `K ⟶ L` of cochain complexes in an abelian category, `K` is acyclic if and only if `L` is, since homology maps are isomorphisms.

For an additive bifunctor `F : A ⥤ B ⥤ D` of abelian categories, additive in each variable and with all total complexes defined, `acyclic_totalComplex_of_kFlat_of_acyclic` assumes that `K` is K-flat for `F` (in the second variable) and acyclic, and that a quasi-isomorphism `P ⟶ G` from a complex `P` that is K-flat in the first variable is supplied; then `Tot F(G, K)` is acyclic. Left K-flatness of `P` makes `Tot F(P, K)` acyclic; K-flatness of `K` carries `P ⟶ G` to a quasi-isomorphism `Tot F(P, K) ⟶ Tot F(G, K)`, so the latter is acyclic.

For the tensor product of sheaves of modules over a sheaf of commutative rings `R` on a site (with weak sheafification of abelian sheaves, `J.WEqualsLocallyBijective`, the tensor bifunctor additive in each variable and all total complexes defined), `acyclic_tensorComplex_of_kFlat_of_acyclic`: if `K` is K-flat and acyclic, then `Tot(G ⊗ K)` is acyclic for every complex `G`. It takes a K-flat resolution of `G` and uses the symmetry of the tensor product to make it K-flat in the first variable. The object, morphism and module universes are independent.

Reference: Stacks Tag [06YU](https://stacks.math.columbia.edu/tag/06YU).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/AcyclicKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
