# Filtered-colimit comparison for cohomological delta functors

Module `StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.FilteredColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D` be a cohomological δ-functor (`CategoryTheory.DeltaFunctor`) from a Grothendieck abelian category `A` to an abelian category `B`, and `I` an index category with exact `I`-colimits in `A` and in `B`.

- `exists_mono_pointwise_injective`: every diagram `G : I ⥤ A` maps to a diagram `E` by a transformation that is a monomorphism at each index, with every `E.obj i` injective (Stacks, Tag 079H, for diagrams). The proof factors `G ⟶ 0` in `I ⥤ A` by Mathlib's functorial mono/injective factorization. Injectivity is at each index, not as an object of `I ⥤ A`.
- `ShortComplex.exact_of_exact_evaluation`: a short complex of diagrams that is exact at each index is exact; `Functor.isZero_of_isZero_obj` and `Limits.isIso_colimit_post_of_natIso` are small helpers.
- `deltaNat`, `topδ₁`, `topδ₂`: the levelwise connecting maps and three-term stretches of the long exact sequences of a pointwise short exact sequence of diagrams; `ladder₁`, `ladder₂` map their colimits to the corresponding stretches for the colimit sequence, with the maps `colimit.post` as vertical arrows.
- `isIso_colimit_post_of_isIso_zero`: if `colimᵢ D⁰(Gᵢ) ⟶ D⁰(colimᵢ Gᵢ)` is an isomorphism for every `G`, `Dⁿ⁺¹` vanishes on injective objects, and `Dⁿ⁺¹` vanishes on the colimit of every pointwise injective diagram, then `colimᵢ Dⁿ(Gᵢ) ⟶ Dⁿ(colimᵢ Gᵢ)` is an isomorphism for every `n` (the induction of Stacks, Tag 01FF).

The induction embeds `G` into a pointwise injective `E` and uses the cokernel sequence `0 → G → E → Q → 0`: the four lemma on `ladder₁` gives a monomorphism in degree `n + 1`, and the square of `ladder₂`, whose connecting maps are epimorphisms by the vanishing hypotheses, gives an epimorphism. The module docstring lists only the degree-zero and colimit-vanishing hypotheses; the theorem also needs vanishing on injectives.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/DeltaFunctor/FilteredColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.DeltaFunctor.topδ₁_map_eval`, `CategoryTheory.DeltaFunctor.topδ₂_map_eval`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
