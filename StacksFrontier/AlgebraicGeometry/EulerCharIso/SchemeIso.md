# Global-sections derived functors under a scheme isomorphism

Module `StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism of schemes f : X ⟶ Y, the instance `Scheme.Modules.isEquivalence_pushforward_of_isIso` says that direct image f_* is an equivalence of the categories of sheaves of modules. The definition `rightDerivedEvaluationTopPushforwardIso` identifies Hⁿ(X, M), the n-th right derived functor of evaluation on the whole space applied to a module M on X, with scalars restricted along f.app ⊤ : Γ(Y, ⊤) ⟶ Γ(X, ⊤), with Hⁿ(Y, f_* M).

It is the composite of two isomorphisms stated over abstract categories:

- `rightDerivedRestrictScalarsObjIso`: for an additive functor F from an abelian category with enough injectives to modules over a ring S, and a ring homomorphism φ : R →+* S (with R and S in one universe), restriction of scalars along φ applied to the n-th right derived functor of F at M is the n-th right derived functor of F followed by restriction of scalars. Restriction of scalars preserves finite limits and colimits (local instances).
- `rightDerivedPrecomposeEquivObjIso`: for an additive equivalence G and an additive functor T, the right derived functors of G ⋙ T at A are those of T at G(A). The higher right derived functors of G vanish by `isZero_rightDerived_succ_of_preservesHomology`, which shows that an additive functor preserving homology has zero right derived functors in positive degree.

On Y the evaluation functor composed with f_* is the evaluation functor on X followed by restriction of scalars, by definition. Two lemmas on global sections complete the file: `Scheme.Hom.stacks_appLE_top_top` says that `f.appLE ⊤ ⊤ h` is `f.app ⊤`, and `Scheme.Hom.appLE_comp_top` that on global sections a composite acts by the two maps in turn.

The isomorphism of k-vector spaces Hⁿ(X, M) ≅ Hⁿ(Y, f_* M) for a morphism Y ⟶ Spec k and the equality of dimensions announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EulerCharIso/SchemeIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyOverFieldPushforwardIso`, `AlgebraicGeometry.finrank_cohomologyOverField_pushforward`, `AlgebraicGeometry.pushforward_comp_evaluation_top`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Hom.appLE_top_top` is `AlgebraicGeometry.Scheme.Hom.stacks_appLE_top_top` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
