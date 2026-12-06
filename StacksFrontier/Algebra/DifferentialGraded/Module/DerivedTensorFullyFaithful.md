# A compactness test for full faithfulness of derived tensor

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFullyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A and B be differential graded algebras over a commutative ring (ring, algebras and modules in one universe) and N a differential graded (A, B)-bimodule. Assume its underlying right B-module determines a compact object of D(B) (`StacksIsCompactObject`, the library's notion, for coproducts indexed in that universe), and that for every integer k the canonical `cohomologyEndomorphismComparison` from Hᵏ(A) to maps N → N[k] in D(B) is bijective. Then `DifferentialGraded.Bimodule.derivedTensorFunctor_fullyFaithful` supplies full faithfulness of derived tensoring with N, D(A) ⥤ D(B); it is a definition, full faithfulness being data. It does not assert essential surjectivity.

A left adjoint is fully faithful when the unit is invertible, so the main step is `isIso_unit_derivedTensorFunctor_adj_derivedHomFunctor`: the unit M → RHom(N, M ⊗ᴸ N) of the tensor–Hom adjunction is invertible. It follows from the dévissage `property_of_coproducts_of_two_out_of_three_of_shifts` (Tag 0FQE) and three general clauses for an adjunction F ⊣ G in `CategoryTheory.Adjunction`. By `isIso_unit_app_sigma`, the unit is invertible at a coproduct of objects where it is invertible if G preserves that coproduct; compactness of N gives this for derived Hom. By `isIso_unit_app_of_mem_distTriang`, for exact functors compatible with shifts, invertibility at two vertices of a distinguished triangle gives it at the third; this is the five lemma applied to the morphism of triangles `unitMapTriangle`. By `isIso_unit_app_shift_of_bijective_map`, if E is a weak triangulated generator and F is bijective on Hom(E, E[n]) for every n, the unit is invertible at every shift of E. The last clause uses `bijective_comp_unit_app_iff`, `Functor.bijective_map_shift`, `Functor.stacks_bijective_map_of_iso` and `CategoryTheory.ObjectProperty.IsWeakTriangulatedGenerator.isIso_of_bijective_comp`: a morphism b : K → X is invertible when composing with b is bijective on maps out of every object isomorphic to a shift of E. It is applied to the regular A-module, a weak generator of D(A), where the cohomology comparison hypothesis gives the required bijectivity (`bijective_cohomologyEndomorphismComparison_iff_shift`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09R9](https://stacks.math.columbia.edu/tag/09R9) | `derivedTensorFunctor_fullyFaithful` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorFullyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Adjunction.isIso_unit_app_sigma_of_preservesColimit`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.bijective_map_of_iso` is `CategoryTheory.Functor.stacks_bijective_map_of_iso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
