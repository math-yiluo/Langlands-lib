import Langlands.Topology.CoveringContractibleLift
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Evaluating locally constant torsor sections in a chosen frame -/

noncomputable section

universe u

open CategoryTheory ContinuousMap

set_option autoImplicit false

namespace Langlands.Topology

variable {A E : Type u} [TopologicalSpace A] [TopologicalSpace E]
  {G : Type u} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  (p : E → A) (hp : IsCoveringMap p)
  (hP : ∀ (g : G) (x : E), p (g • x) = p x)
  (hT : ∀ x y : E, p x = p y → ∃! g : G, g • x = y)
  (s : C(A, E)) (hs : p ∘ s = id)

include hs in
private theorem hsection (a : A) : p (s a) = a := congrFun hs a

private def deckCoordinate (x : E) : G :=
  Classical.choose (hT (s (p x)) x (hsection p s hs (p x)))

omit [ContinuousConstSMul G E] in
private theorem deckCoordinate_apply (x : E) : deckCoordinate p hT s hs x • s (p x) = x :=
  (Classical.choose_spec (hT (s (p x)) x (hsection p s hs (p x)))).1

omit [ContinuousConstSMul G E] in
private theorem deckCoordinate_eq (x : E) (g : G) (hg : g • s (p x) = x) :
    deckCoordinate p hT s hs x = g :=
  ((Classical.choose_spec (hT (s (p x)) x (hsection p s hs (p x)))).2 g hg).symm

omit [ContinuousConstSMul G E] in
include hP in
private theorem deckCoordinate_smul (g : G) (x : E) :
    deckCoordinate p hT s hs (g • x) = g * deckCoordinate p hT s hs x := by
  apply deckCoordinate_eq p hT s hs
  rw [hP, mul_smul, deckCoordinate_apply]

include hp hP in
private theorem isLocallyConstant_deckCoordinate : IsLocallyConstant (deckCoordinate p hT s hs) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  let g := deckCoordinate p hT s hs x
  let i (a : A) := g • s a
  have hi : Continuous i := (s.continuous).const_smul g
  have hpi : p ∘ i = id := by funext a; exact (hP g (s a)).trans (hsection p s hs a)
  have hloc : IsLocalHomeomorph i :=
    IsLocalHomeomorph.of_comp (by rw [hpi]; exact (Homeomorph.refl A).isLocalHomeomorph)
      hp.isLocalHomeomorph hi
  refine ⟨Set.range i, ?_, ⟨p x, deckCoordinate_apply p hT s hs x⟩, ?_⟩
  · rw [← Set.image_univ]
    exact hloc.isOpenMap _ isOpen_univ
  · rintro _ ⟨a, rfl⟩
    apply deckCoordinate_eq p hT s hs
    change g • s (p (i a)) = i a
    have ha : p (i a) = a := congrFun hpi a
    rw [ha]

variable (R : Type u) [CommRing R] (M : Action (ModuleCat.{u} R) G)

/-- Locally constant functions intertwining the deck and module actions. -/
def equivariantLocallyConstantSections : Submodule R (LocallyConstant E M.V) where
  carrier := {t | ∀ (g : G) (x : E), t (g • x) = (M.ρ g).asHom (t x)}
  zero_mem' := fun _ _ => by simp
  add_mem' {t u} ht hu := fun g x => by simp [ht g x, hu g x]
  smul_mem' r t ht := fun g x => by simp [ht g x]

/-- A section of a covering torsor identifies its equivariant locally constant
sections with locally constant functions on the base, by restriction to that section. -/
def equivariantLocallyConstantSectionsTrivialization :
    equivariantLocallyConstantSections (E := E) R M ≃ₗ[R] LocallyConstant A M.V where
  toFun t := ⟨t.1 ∘ s, t.1.isLocallyConstant.comp_continuous s.continuous⟩
  invFun v := ⟨⟨fun y => (M.ρ (deckCoordinate p hT s hs y)).asHom (v (p y)),
    (isLocallyConstant_deckCoordinate p hp hP hT s hs).comp₂
      (v.isLocallyConstant.comp_continuous hp.continuous) (fun g z => (M.ρ g).asHom z)⟩,
    fun g y => by
      change (M.ρ (deckCoordinate p hT s hs (g • y))).asHom (v (p (g • y))) = _
      rw [hP, deckCoordinate_smul p hP hT s hs, map_mul, End.mul_asHom]
      rfl⟩
  left_inv t := by
    apply Subtype.ext
    ext y
    change (M.ρ (deckCoordinate p hT s hs y)).asHom (t.1 (s (p y))) = t.1 y
    rw [← t.2, deckCoordinate_apply]
  right_inv v := by
    ext a
    have he : deckCoordinate p hT s hs (s a) = 1 :=
      deckCoordinate_eq p hT s hs _ 1 (by rw [hsection p s hs, one_smul])
    change (M.ρ (deckCoordinate p hT s hs (s a))).asHom (v (p (s a))) = v a
    rw [he, map_one, hsection p s hs]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over a preconnected base, evaluation at a point of the chosen section identifies
all equivariant locally constant functions with the coefficient module. -/
def equivariantLocallyConstantSectionsEquiv [PreconnectedSpace A] (x : A) :
    equivariantLocallyConstantSections (E := E) R M ≃ₗ[R] M.V :=
  (equivariantLocallyConstantSectionsTrivialization p hp hP hT s hs R M).trans
    { toFun := fun v => v x
      invFun := LocallyConstant.const A
      left_inv := fun v => LocallyConstant.ext fun a => v.isLocallyConstant.apply_eq_of_preconnectedSpace x a
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- On a connected open with a chosen section, evaluation at any lift of a point
is a linear equivalence. The deck transformation from the chosen lift acts
invertibly on the coefficient module. -/
def equivariantLocallyConstantSectionsEquivAt [PreconnectedSpace A] (x : E) :
    equivariantLocallyConstantSections (E := E) R M ≃ₗ[R] M.V :=
  (equivariantLocallyConstantSectionsEquiv p hp hP hT s hs R M (p x)).trans
    (Iso.toLinearEquiv (M.ρAut (deckCoordinate p hT s hs x)).asIso)

@[simp] theorem equivariantLocallyConstantSectionsEquivAt_apply [PreconnectedSpace A]
    (x : E) (t : equivariantLocallyConstantSections (E := E) R M) :
    equivariantLocallyConstantSectionsEquivAt p hp hP hT s hs R M x t = t.val x := by
  change (M.ρ (deckCoordinate p hT s hs x)).asHom (t.val (s (p x))) = t.val x
  rw [← t.property, deckCoordinate_apply]

end Langlands.Topology
