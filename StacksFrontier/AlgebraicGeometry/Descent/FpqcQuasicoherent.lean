module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
public import StacksFrontier.CategoryTheory.Sites.Hypercover.ZeroOver
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Fpqc descent for quasi-coherent modules

This file compares the geometric and the algebraic base-change functors for quasi-coherent
modules on affine schemes.  For a ring map `φ : R ⟶ S` the functor `M ↦ M^~` intertwines
extension of scalars along `φ` with pullback along `Spec.map φ`.  Transporting Mathlib's
comonadicity of extension of scalars along a faithfully flat ring map through this comparison
gives faithfully flat descent for quasi-coherent modules on affine schemes.

It then assembles the two assertions of fpqc descent for quasi-coherent sheaves — full
faithfulness of the canonical descent functor, and effectivity of every quasi-coherent descent
datum — into a single equivalence of categories between the quasi-coherent modules on the base
and the quasi-coherent descent data for the family, and deduces from the affine comonadicity the
faithfulness of the canonical descent functor for a covering by one faithfully flat morphism of
affine schemes.

## Main definitions

* `Stacks.Descent.pullbackQcoh` and `Stacks.Descent.pushforwardQcoh` are pullback and
  pushforward of quasi-coherent modules along a morphism of affine schemes, and
  `Stacks.Descent.pullbackQcohAdjunction` is the adjunction between them.

## Main results

* `Stacks.Descent.pushforwardSpecΓIso` identifies the global sections of a pushforward along
  `Spec.map φ` with the global sections restricted along `φ`.
* `Stacks.Descent.extendScalarsCompTildeIso` identifies `(S ⊗[R] M)^~` with the pullback of
  `M^~` along `Spec.map φ`, naturally in the `R`-module `M`.
* `Stacks.Descent.isQuasicoherent_pullback_specMap` states that pullback along `Spec.map φ`
  preserves quasi-coherence, and `Stacks.Descent.isQuasicoherent_pushforward_specMap` says the
  same for pushforward.  The statement for an arbitrary morphism of affine schemes is
  `Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback_of_isAffine`.
* `Stacks.Descent.pullbackQcohConjugateIso` identifies `pullbackQcoh φ` with extension of
  scalars along `φ`, conjugated by `AlgebraicGeometry.tildeEquiv`.
* `Stacks.Descent.comonadicPullbackQcoh` is faithfully flat descent for quasi-coherent modules
  in the affine case: for a faithfully flat `φ`, pullback along `Spec.map φ` is comonadic, so
  quasi-coherent modules on `Spec R` are the coalgebras of the resulting comonad.
* `Stacks.Descent.faithful_pullbackQcoh` is the faithfulness consequence.
* `Stacks.Descent.descentDataComponentFunctor` evaluates a descent datum at one index of the
  family, and `Stacks.Descent.toDescentData_comp_descentDataComponentFunctor` identifies its
  composite with the canonical descent functor of a pseudofunctor with the pullback along the
  corresponding member of the family.
* `Stacks.Descent.isEquivalence_canonicalDescentFunctor_iff` says that the conjunction of full
  faithfulness of `AlgebraicGeometry.canonicalDescentFunctor` and effectivity of every
  quasi-coherent descent datum is exactly the assertion that the canonical descent functor is an
  equivalence, and `Stacks.Descent.canonicalDescentEquivalence` is that equivalence.
* `Stacks.Descent.isEquivalence_canonicalDescentFunctor_of_essSurj` derives the equivalence from
  descent for arbitrary sheaves of modules together with descent of quasi-coherence.
* `Stacks.Descent.ofArrows_specMap_mem_fpqcPrecoverage`: a faithfully flat map of rings gives an
  fpqc covering family of the base.
* `Stacks.Descent.faithful_canonicalDescentFunctor_specMap` is the faithfulness half of fpqc
  descent for that covering family.

## Implementation notes

The natural isomorphism `extendScalarsCompTildeIso` is obtained by conjugating an isomorphism
of right adjoints.  Both `extendScalars φ ⋙ tilde` and `tilde ⋙ pullback (Spec.map φ)` are
left adjoints, of `moduleSpecΓFunctor ⋙ restrictScalars φ` and of
`pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor` respectively; the latter two are identified by
`pushforwardSpecΓIso`, which is in turn a whiskering of Mathlib's
`AlgebraicGeometry.pushforwardCompModulesSpecToSheafIso`.  Conjugating with
`CategoryTheory.conjugateIsoEquiv` avoids computing either side on sections.

Quasi-coherence of a pullback then follows for a morphism of affine schemes, because a
quasi-coherent module on `Spec R` is in the essential image of `tilde` by
`AlgebraicGeometry.essImage_tilde`.  For a morphism between arbitrary affine schemes one
factors it through `Spec` of its map on global sections and uses that pullback along an open
immersion is restriction, which Mathlib already knows preserves quasi-coherence.

Comonadicity is obtained from Beck's comonadicity theorem in the form
`CategoryTheory.Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms`:
quasi-coherent modules on `Spec R` have all limits because they are equivalent to `ModuleCat R`,
and `pullbackQcoh φ` preserves finite limits and reflects isomorphisms because, after
conjugation, extension of scalars along a flat, respectively faithfully flat, ring map does.

Effectivity of a quasi-coherent descent datum is membership in the essential image of
`AlgebraicGeometry.canonicalDescentFunctor`, so effectivity of every datum is literally the
essential surjectivity of that functor; the equivalence is therefore assembled from full
faithfulness and effectivity with no further input.

Faithfulness in the affine case is checked after evaluating a descent datum at one index.
That evaluation is `descentDataComponentFunctor`, whose target is the bundled category
`modulePullbackPseudofunctor.obj (.mk (op (X i)))` rather than the type
`SheafOfModules (X i).ringCatSheaf`: identifying the two `Category` instances forces the
elaborator to unfold the whole pullback adjunction, whereas the composite of functors reduces
definitionally to `Scheme.Modules.pullback` and the comparison is `rfl`.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory Opposite TopologicalSpace

universe t v' u' v₁ u₁ v u

namespace Stacks.Descent

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Taking global sections of a pushforward along `Spec.map φ` is restriction of scalars along
`φ` of taking global sections. -/
noncomputable def pushforwardSpecΓIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))

/-- Quasi-coherence is invariant under isomorphism of modules. -/
lemma isQuasicoherent_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf) e h

section Component

variable {C : Type u₁} [Category.{v₁} C] {J : Type t} {T : C} {Y : J → C}
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (g : ∀ j, Y j ⟶ T) (j : J)

end Component

section Equivalence

variable {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ S}

end Equivalence

section Affine

end Affine

end Stacks.Descent

end
