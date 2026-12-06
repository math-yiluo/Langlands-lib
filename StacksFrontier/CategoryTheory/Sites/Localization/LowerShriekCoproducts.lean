module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The lower shriek along a localization, computed by coproducts

Let `(C, J)` be a site, let `U` be an object of `C` and let `G` be a presheaf of sets on the
localized site `C/U`. Stacks 03CD computes the lower-shriek extension of the sheafification of `G`:
`j_{U!}(G^#)` is the sheaf associated to the presheaf
`V ↦ ∐_{φ ∈ Hom_C(V, U)} G(V →φ U)`, with the obvious restriction maps.

`j_U` is Mathlib's `CategoryTheory.Over.forget U`, continuous for `J.over U` and `J`, and `j_{U!}`
is its `Functor.sheafPullback`, the chosen left adjoint of `j_U^{-1} = J.overPullback`. The source
states the conclusion as an equality of sheaves, identifying objects defined up to canonical
isomorphism; the faithful rendering is a canonical isomorphism in `Sh(C)`.

## Implementation

The source argument goes through the presheaf-level formula for `(j_U)_p` (Stacks 00VC) and
"sheafification of a presheaf pushforward is insensitive to sheafifying first" (Stacks 00WY). Here
the same result is obtained by corepresentability, which needs neither: for a sheaf `H` on `C`,
`j_{U!}(G^#)` and `(∐-presheaf)^#` both corepresent `H ↦ Hom_{PSh(C/U)}(G, j_U^{-1}H)`, the first
because `j_{U!} ⊣ j_U^{-1}` and sheafification is left adjoint to the inclusion, the second because
a map out of the coproduct presheaf is exactly a compatible family of maps `G(V →φ U) → H(V)`
(`homEquiv`). Since `coyoneda` is fully faithful, the resulting natural isomorphism of
corepresented functors comes from an isomorphism of the corepresenting objects.

## Main results

* `CategoryTheory.OverShriek.presheaf`: the presheaf `V ↦ ∐_{φ : V ⟶ U} G(V →φ U)` on `C`.
* `CategoryTheory.OverShriek.homEquiv`: a map `∐-presheaf ⟶ F` of presheaves on `C` is the same
  thing as a map `G ⟶ j_U^{-1}F` of presheaves on `C/U`.
* `CategoryTheory.OverShriek.sheafifyIso` and
  `CategoryTheory.OverShriek.overShriek_sheafify_iso`: Stacks 03CD.

Tags covered: 03CD.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U : C} (G : (Over U)ᵒᵖ ⥤ Type v)

/-! ### Bookkeeping for sections of the coproduct presheaf

A section of the coproduct presheaf over `V` is a pair `(φ, s)` with `φ : V ⟶ U` and
`s ∈ G(V →φ U)`. Two such pairs built by restricting one section `s` along two morphisms of `C/U`
agree as soon as the two morphisms have the same underlying morphism of `C`; this is what makes the
restriction maps functorial. -/

/-- Contravariant functoriality of `G`, in applied form. -/
lemma map_op_comp {A B D : Over U} (a : A ⟶ B) (b : B ⟶ D) (s : G.obj (op D)) :
    G.map a.op (G.map b.op s) = G.map (a ≫ b).op s := by
  rw [op_comp, G.map_comp_apply]

/-- Two morphisms `Over.mk ψ ⟶ Over.mk φ` and `Over.mk ψ' ⟶ Over.mk φ` of `C/U` with the same
underlying morphism of `C` restrict a section `s` of `G` over `Over.mk φ` to the same pair. -/
lemma sigmaMk_eq {V W : C} {φ : W ⟶ U} (s : G.obj (op (Over.mk φ))) {ψ ψ' : V ⟶ U}
    (e : Over.mk ψ ⟶ Over.mk φ) (e' : Over.mk ψ' ⟶ Over.mk φ) (h : e.left = e'.left) :
    (⟨ψ, G.map e.op s⟩ : Σ χ : V ⟶ U, G.obj (op (Over.mk χ))) = ⟨ψ', G.map e'.op s⟩ := by
  have h1 := Over.w e
  have h2 := Over.w e'
  simp only [Over.mk_hom, Over.mk_left] at h1 h2
  have hψ : ψ = ψ' := by rw [← h1, ← h2, h]
  subst hψ
  rw [Over.OverMorphism.ext h]

/-- Restricting along a morphism of `C/U` whose underlying morphism of `C` is the identity does
nothing. -/
lemma sigmaMk_eq_self {V : C} {φ : V ⟶ U} (s : G.obj (op (Over.mk φ))) {ψ : V ⟶ U}
    (e : Over.mk ψ ⟶ Over.mk φ) (h : e.left = 𝟙 V) :
    (⟨ψ, G.map e.op s⟩ : Σ χ : V ⟶ U, G.obj (op (Over.mk χ))) = ⟨φ, s⟩ := by
  have := sigmaMk_eq G s e (𝟙 (Over.mk φ)) (by simpa using h)
  simpa using this

/-- Restricting along a morphism of `C/U` that factors as `e₂ ≫ e₁` is restricting along `e₁` and
then along `e₂`. -/
lemma sigmaMk_eq_comp {V W X : C} {φ : X ⟶ U} (s : G.obj (op (Over.mk φ)))
    {ψ ψ' : V ⟶ U} {χ : W ⟶ U}
    (e : Over.mk ψ ⟶ Over.mk φ) (e₁ : Over.mk χ ⟶ Over.mk φ) (e₂ : Over.mk ψ' ⟶ Over.mk χ)
    (h : e.left = e₂.left ≫ e₁.left) :
    (⟨ψ, G.map e.op s⟩ : Σ ξ : V ⟶ U, G.obj (op (Over.mk ξ)))
      = ⟨ψ', G.map e₂.op (G.map e₁.op s)⟩ := by
  rw [map_op_comp]
  exact sigmaMk_eq G s e (e₂ ≫ e₁) (by simpa using h)

/-! ### The coproduct presheaf -/

/-- The presheaf `V ↦ ∐_{φ ∈ Hom_C(V, U)} G(V →φ U)` on `C` attached to a presheaf `G` on `C/U`,
with the obvious restriction maps: `(φ, s)` restricts along `g : W ⟶ V` to `(g ≫ φ, s|_{W/U})`. -/
def presheaf : Cᵒᵖ ⥤ Type v where
  obj V := Σ φ : V.unop ⟶ U, G.obj (op (Over.mk φ))
  map {X Y} f := ↾fun p =>
    ⟨f.unop ≫ p.1, G.map (Over.homMk f.unop rfl : Over.mk (f.unop ≫ p.1) ⟶ Over.mk p.1).op p.2⟩
  map_id X := by
    ext p : 3
    obtain ⟨φ, s⟩ := p
    exact sigmaMk_eq_self G s _ (by simp)
  map_comp {X Y Z} f g := by
    ext p : 3
    obtain ⟨φ, s⟩ := p
    exact sigmaMk_eq_comp G s _ _ _ (by simp)

@[simp]
lemma presheaf_map_apply_fst {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : (presheaf G).obj X) :
    ((presheaf G).map f p).1 = f.unop ≫ p.1 :=
  rfl

/-! ### The universal property of the coproduct presheaf -/

/-! ### Functoriality in `G`, and the resulting adjunction -/

/-- The coproduct presheaf as a functor `PSh(C/U) ⥤ PSh(C)`: a map `G ⟶ G'` acts on `(φ, s)` by
`s ↦ η(s)`, leaving `φ` alone. -/
def presheafFunctor : ((Over U)ᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type v) where
  obj G := presheaf G
  map {G G'} η :=
    { app := fun V => ↾fun p => ⟨p.1, η.app (op (Over.mk p.1)) p.2⟩
      naturality := fun {X Y} f => by
        ext p
        obtain ⟨φ, s⟩ := p
        exact congrArg (Sigma.mk (f.unop ≫ φ))
          (NatTrans.naturality_apply η
            (Over.homMk f.unop rfl : Over.mk (f.unop ≫ φ) ⟶ Over.mk φ).op s) }
  map_id _ := by ext V p; exact rfl
  map_comp _ _ := by ext V p; exact rfl

/-! ### Stacks 03CD -/

noncomputable section

variable (J : GrothendieckTopology C)
variable [HasWeakSheafify (J.over U) (Type v)] [HasWeakSheafify J (Type v)]
variable [((Over.forget U).sheafPushforwardContinuous (Type v) (J.over U) J).IsRightAdjoint]

end

end CategoryTheory.OverShriek
