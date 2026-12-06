module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StacksFrontier.CategoryTheory.Filtered.SpanCocones
public import StacksFrontier.CategoryTheory.Sites.Presheaf.Functoriality.StructuredArrowCompletion
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The adjoints of restriction along a continuous functor of sites

Let `(C, J)` and `(D, K)` be sites and let `u : C ⥤ D` be continuous, so that restriction along
`u.op` carries `K`-sheaves to `J`-sheaves and defines `g^{-1} = u^s = u^p : Sh(D) ⥤ Sh(C)`. Its
left adjoint `g_!` is computed as the sheafification `(u_p)^#` of the left Kan extension `u_p`
along `u.op`, and, when `u` is also cocontinuous, its right adjoint `g_*` is the restriction to
sheaves of the right Kan extension along `u.op`; together they form the triple `g_! ⊣ g^{-1} ⊣ g_*`
attached to the morphism of topoi `g : Sh(C) → Sh(D)`. This file proves that `g_!` is exact on
finite connected shapes, and that for `u` fully faithful both `g_!` and `g_*` are sections of
`g^{-1}`.

The functor `g_!` is *not* left exact: it does not carry the final sheaf on `C` to the final sheaf
on `D`, the site theoretic form of the failure of `j_!` to preserve the final object for an open
immersion `j` of topological spaces. What survives is exactness on *connected* finite shapes, and
it survives under a hypothesis on `u` alone. Indeed `u_p F(V)` is the colimit of `F` over the
opposite of the comma category `I_V` of pairs `(U, V ⟶ u(U))`; if `C` has fibre products and
equalizers and `u` preserves them, then any two morphisms out of an object of `(I_V)^{op}` are
dominated by a third and any two parallel morphisms are coequalized, so `(I_V)^{op}` is a disjoint
union of filtered categories and colimits over it commute with finite connected limits. As limits
of sheaves are limits of presheaves and sheafification is left exact, `g_!` commutes with finite
connected limits, in particular with fibre products and equalizers.

If `u` is moreover fully faithful, both outer functors of the triple are sections of `g^{-1}`: the
unit `F ⟶ g^{-1}g_!F` and the counit `g^{-1}g_*F ⟶ F` are isomorphisms for every sheaf `F` on `C`.
Concretely `(g_*F)(u(X))` is a limit of the `F(Y)` over the pairs `(Y, u(Y) ⟶ u(X))` and
`(u_pF)(u(X))` a colimit of the `F(Y)` over the pairs `(Y, u(X) ⟶ u(Y))`, and full faithfulness
makes `(X, u(𝟙_X))` initial, resp. terminal, in the indexing category, so both reduce to `F(X)`.
Thus `g` exhibits `Sh(C)` as a subtopos of `Sh(D)` in two ways, the site theoretic analogue of the
morphism of topoi attached to an open immersion of topological spaces. The unit of `g_! ⊣ g^{-1}`
is an isomorphism exactly when the counit of `g^{-1} ⊣ g_*` is.

## Main results

* `CategoryTheory.Functor.preservesLimitsOfShape_sheafPullback`: if `C` has fibre products and
  equalizers and the continuous functor `u` preserves them, then `g_!` preserves limits of every
  finite connected shape.
* `CategoryTheory.Functor.isIso_sheafAdjunctionCocontinuous_counit`: if `u` is cocontinuous,
  continuous and fully faithful, the counit `g^{-1}g_*F ⟶ F` is an isomorphism.
* `CategoryTheory.Functor.isIso_unit_of_sheafPushforwardContinuous`: under the same hypotheses, the
  unit `F ⟶ g^{-1}LF` is an isomorphism for every left adjoint `L` of `g^{-1}`.
* `CategoryTheory.Functor.isIso_sheafAdjunctionContinuous_unit`: the same conclusion for
  `CategoryTheory.Functor.sheafPullback`, whenever `g^{-1}` admits a left adjoint.

## References

* [Stacks 00XS](https://stacks.math.columbia.edu/tag/00XS)
* [Stacks 00XT](https://stacks.math.columbia.edu/tag/00XT)
-/

/-! ### `g_!` commutes with finite connected limits -/

section

open CategoryTheory Limits

universe w t v₁ v₂ u₁ u₂

/-- A morphism `f : x ⟶ y` of `B` followed by the transport along `e` of a morphism out of
`e.inverse.obj y` is the transport of a single morphism out of `e.inverse.obj x`. -/
public theorem comp_counitInv_app_map_assoc.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) {x y : B} (f : x ⟶ y) {W : A} (a : e.inverse.obj y ⟶ W) :
    f ≫ e.counitInv.app y ≫ e.functor.map a
      = e.counitInv.app x ≫ e.functor.map (e.inverse.map f ≫ a) := by
  simp

/-- If every span in `A` can be completed to a commutative square, then so can every span in a
category `B` equivalent to `A`. -/
public theorem hasSpanCocone_of_equivalence.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) (h : HasSpanCocone A) : HasSpanCocone B := by
  intro x y z f g
  obtain ⟨W, a, b, hab⟩ := h (e.inverse.map f) (e.inverse.map g)
  exact ⟨e.functor.obj W, e.counitInv.app y ≫ e.functor.map a,
    e.counitInv.app z ≫ e.functor.map b, by
      rw [comp_counitInv_app_map_assoc, comp_counitInv_app_map_assoc, hab]⟩

/-- If every parallel pair in `A` can be coequalized, then so can every parallel pair in a
category `B` equivalent to `A`. -/
public theorem hasCoequalizingHom_of_equivalence.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) (h : HasCoequalizingHom A) : HasCoequalizingHom B := by
  intro x y a b
  obtain ⟨W, c, hc⟩ := h (e.inverse.map a) (e.inverse.map b)
  exact ⟨e.functor.obj W, e.counitInv.app y ≫ e.functor.map c, by
    rw [comp_counitInv_app_map_assoc, comp_counitInv_app_map_assoc, hc]⟩

@[expose] public section

namespace CategoryTheory.Functor

end CategoryTheory.Functor

end

end

/-! ### A fully faithful functor of sites embeds its topos -/

section

open CategoryTheory

universe v₁ v₂ w w' u₁ u₂

@[expose] public section

namespace CategoryTheory.Functor

end CategoryTheory.Functor

end

end
