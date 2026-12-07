# Evaluating objects of composite and curried functors everywhere

Module `Langlands.Tactic.FunctorObjUnfold`, namespace
`Langlands.Tactic.FunctorObjUnfold`. It defines the tactic
`unfold_functor_obj` and its helper functions `unfoldable`, `toMk?`,
`unfoldObjApp?` and `unfoldObjApps`, and proves no mathematics. It imports
`Mathlib.CategoryTheory.Functor.Basic`.

## The problem

Natural transformations between bifunctors, such as the tensor comparison of
a monoidal functor, have components whose types are written with the
bifunctors themselves, for instance
`(((((Functor.whiskeringLeft₂ E).obj F₁).obj F₂).obj H).obj X).obj Y` for
`(H.obj (F₁.obj X)).obj (F₂.obj Y)`, or `((curriedTensor C).obj X).obj Y` for
`X ⊗ Y`. The simplification lemmas `Functor.comp_obj`,
`Functor.whiskeringLeft₂_obj_obj_obj_obj_obj`,
`Functor.postcompose₂_obj_obj_obj_obj`, `curriedTensor_obj_obj` and their
relatives rewrite the fully applied forms under `dsimp` wherever they occur,
implicit arguments included. No such lemma matches a partially applied form
such as the functor `((Functor.postcompose₂.obj L).obj (curriedTensor C)).obj A`,
which occurs as the implicit functor argument of a component
`(ψ.app A).app B`, so `dsimp` leaves those unchanged; `unfold_functor_obj`
evaluates them as well.

The conversions of the tactics `hkapply` and `kexact` (module
`Langlands.Tactic.KernelCongr`) compare two applications of the same
projection, such as `Functor.obj F X` and `Functor.obj G Y`, argument by
argument when the structure arguments `F` and `G` have the same head
constant. If one side writes an object as `(F₁ ⋙ F₂).obj X` and the other as
`F₂.obj (F₁.obj X)`, or one side as
`((curriedTensor C).obj (L.obj X)).obj (L.obj Y)` and the other through
`whiskeringLeft₂`, this comparison pairs arguments that are not definitionally
equal, and the resulting proof does not type-check. `unfold_functor_obj`
removes these forms on both sides before such a conversion.

## The tactic

`unfold_functor_obj at h₁ … hₙ ⊢` replaces, in the types of the hypotheses
`h₁ … hₙ` and in the goal, every application `F.obj X` and `F.map f` (the
projections `Functor.obj` and `Functor.map`) whose functor `F` is built by one
of the constants listed in `unfoldable` or is given by `Functor.mk`, by the
value of the field `obj` or `map` of `F` applied to `X` or to `f`:

* `unfoldable` lists `Functor.comp`, `Functor.id`, `Functor.flip`,
  `Functor.whiskeringLeft`, `Functor.whiskeringRight`,
  `Functor.whiskeringLeft₂`, `Functor.postcompose₂` and
  `MonoidalCategory.curriedTensor`;
* `toMk? F n` unfolds `F` by at most `n` δ-reductions of these constants
  until it is an application of `Functor.mk`;
* `unfoldObjApp? e` selects the field `obj` or `map` of that `Functor.mk`
  and β-reduces it at the arguments of `e`;
* `unfoldObjApps e` applies `unfoldObjApp?` to every subterm of `e`, from the
  leaves up (`Core.transform`), and visits each result again, so that nested
  applications such as `((F.obj X).obj Y)` for a curried bifunctor `F` are
  evaluated completely.

For example `(F ⋙ G).obj X` becomes `G.obj (F.obj X)`, `(𝟭 C).obj X` becomes
`X`, `((curriedTensor C).obj X).obj Y` becomes `X ⊗ Y`, and
`(((((Functor.whiskeringLeft₂ E).obj F₁).obj F₂).obj H).obj X).obj Y` becomes
`(H.obj (F₁.obj X)).obj (F₂.obj Y)`.

Each replacement is a δ-reduction of a definition, a projection of a
structure instance and β-reductions, so the new type is definitionally equal
to the old one. The tactic installs it with `MVarId.replaceLocalDeclDefEq`
and `MVarId.replaceTargetDefEq`; the kernel checks the conversion when the
declaration is added to the environment. A hypothesis or goal without such
applications is left unchanged, and the tactic does not fail on it.
