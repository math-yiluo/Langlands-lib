import Langlands.Stabilization.TwistedElliptic.MarkedClass

/-! # Evaluating a continuous dual class on total Weil cycles -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace WeilChain

abbrev Chains (W : Type*) (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] :=
  Multiplicative (W →₀ X) × Multiplicative Y

variable {W X Y G : Type*} [AddCommGroup X] [AddCommGroup Y] [CommGroup G]

def bar (w : W) (x : Multiplicative X) : Chains W X Y :=
  (ofAdd (Finsupp.single w x.toAdd), 1)

def vertex (y : Multiplicative Y) : Chains W X Y := (1, y)

def evaluate (a : W → Multiplicative X →* G) (b : Multiplicative Y →* G) :
    Chains W X Y →* G :=
  (AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun w => MonoidHom.toAdditiveRight (a w))).coprod b

theorem evaluate_bar (a : W → Multiplicative X →* G) (b : Multiplicative Y →* G)
    (w : W) (x : Multiplicative X) : evaluate a b (bar w x) = a w x := by
  rw [evaluate, MonoidHom.coprod_apply, bar, map_one, mul_one]
  exact congrArg Additive.toMul (Finsupp.liftAddHom_apply_single
    (fun s => MonoidHom.toAdditiveRight (a s)) w x.toAdd)

theorem evaluate_vertex (a : W → Multiplicative X →* G) (b : Multiplicative Y →* G)
    (y : Multiplicative Y) : evaluate a b (vertex y) = b y := by
  rw [evaluate, MonoidHom.coprod_apply, vertex, map_one, one_mul]

theorem ext {g h : Chains W X Y →* G}
    (ha : ∀ w x, g (bar w x) = h (bar w x)) (hb : ∀ y, g (vertex y) = h (vertex y)) :
    g = h := by
  have e : g.comp (MonoidHom.inl _ _) = h.comp (MonoidHom.inl _ _) := by
    apply MonoidHom.toAdditiveRight.injective
    apply Finsupp.liftAddHom.symm.injective
    exact funext fun w => AddMonoidHom.ext fun x => congrArg Additive.ofMul (ha w (ofAdd x))
  refine MonoidHom.ext fun ⟨x,y⟩ => ?_
  have ex : g (x,1) = h (x,1) := DFunLike.congr_fun e x
  have ey : g (1,y) = h (1,y) := hb y
  rw [show (x,y) = (x,1) * (1,y) by simp, map_mul, map_mul, ex, ey]

theorem evaluate_mul (a c : W → Multiplicative X →* G) (b d : Multiplicative Y →* G) :
    evaluate (a * c) (b * d) = evaluate a b * evaluate c d := by
  apply WeilChain.ext
  · intro w x
    rw [evaluate_bar, MonoidHom.mul_apply, evaluate_bar, evaluate_bar]
    rfl
  · intro y
    simp only [evaluate_vertex, MonoidHom.mul_apply]

theorem evaluate_one :
    evaluate (1 : W → Multiplicative X →* G) (1 : Multiplicative Y →* G) = 1 := by
  apply WeilChain.ext
  · intro w x
    rw [evaluate_bar]
    rfl
  · intro y
    rw [evaluate_vertex]
    rfl

private theorem extends_iff {A B : Type*} [CommGroup A] [CommGroup B]
    (d : A →* B) (e : A →* ℂˣ) :
    (∃ t : B →* ℂˣ, t.comp d = e) ↔ ∀ x : d.ker, e x.val = 1 := by
  constructor
  · rintro ⟨t,rfl⟩ x
    exact (congrArg t (show d x.val = 1 from x.property)).trans (map_one t)
  · intro h
    have hk : d.ker ≤ e.ker := fun x hx => h ⟨x,hx⟩
    obtain ⟨t,ht⟩ := Langlands.Topology.exists_complex_character_extension
      (QuotientGroup.kerLift d) (QuotientGroup.kerLift_injective d) (QuotientGroup.lift _ e hk)
    exact ⟨t,MonoidHom.ext fun x => DFunLike.congr_fun ht (QuotientGroup.mk x)⟩

end WeilChain

namespace TorusDual

open WeilChain

variable {F : Type} [Field F] {W : Type u} [Group W]
  {S R : CommGroupScheme (Spec (CommRingCat.of F))}
  (p : W →* Gal(AlgebraicClosure F/F)) (f : R.toGrp ⟶ S.toGrp)

abbrev Lattice (T : CommGroupScheme (Spec (CommRingCat.of F))) := Multiplicative (Adelic.X T)

/-- Inverse Galois action for the right module convention on bar chains. -/
def rightAction (S : CommGroupScheme (Spec (CommRingCat.of F))) (w : W) :
    Lattice S →* Lattice S :=
  (Adelic.latticeAction S (p w)⁻¹).toAddMonoidHom.toMultiplicative

/-- The total chain differential in degree one. -/
def differential₁ : Chains W (Adelic.X S) (Adelic.X R) →* Lattice S :=
  evaluate (fun w => (MonoidHom.id (Lattice S))⁻¹ * rightAction p S w) (push f)

abbrev ChainCycles := (differential₁ p f).ker

theorem differential₁_bar (w : W) (x : Lattice S) :
    differential₁ p f (bar w x) = x⁻¹ * rightAction p S w x := by
  rw [differential₁, evaluate_bar]
  rfl

theorem differential₁_vertex (y : Lattice R) :
    differential₁ p f (vertex y) = push f y := evaluate_vertex _ _ _

variable [TopologicalSpace W]

theorem evaluate_boundary (t : Points S) :
    evaluate ((weilComplex p f).boundary t).1 ((weilComplex p f).boundary t).2 =
    t.comp (differential₁ p f) := by
  apply WeilChain.ext
  · intro w x
    rw [evaluate_bar, MonoidHom.comp_apply, differential₁_bar, map_mul, map_inv]
    rfl
  · intro y
    rw [evaluate_vertex, MonoidHom.comp_apply, differential₁_vertex]
    rfl

/-- Divisibility of the complex units makes total cycles a separating
family of tests for equality with the trivial cohomology class. -/
theorem classOf_eq_one_iff_evaluate (a : cycles p f) :
    classOf p f a = 1 ↔ ∀ x : ChainCycles p f, evaluate a.val.1 a.val.2 x.val = 1 := by
  rw [classOf_eq_one, ← WeilChain.extends_iff]
  apply exists_congr
  intro t
  rw [← evaluate_boundary]
  constructor
  · intro h
    rw [h]
  · intro h
    apply Prod.ext
    · refine funext fun w => MonoidHom.ext fun x => ?_
      have he := DFunLike.congr_fun h (bar w x)
      rw [evaluate_bar, evaluate_bar] at he
      exact he.symm
    · refine MonoidHom.ext fun y => ?_
      have he := DFunLike.congr_fun h (vertex y)
      rw [evaluate_vertex, evaluate_vertex] at he
      exact he.symm

/-- Evaluation of total cocycles restricted to the kernel of the
chain differential. -/
def onCycles : cycles p f →* (ChainCycles p f →* ℂˣ) where
  toFun a := (evaluate a.val.1 a.val.2).comp (ChainCycles p f).subtype
  map_one' := by
    change (evaluate (1 : W → Points S) (1 : Points R)).comp (ChainCycles p f).subtype = 1
    rw [evaluate_one]
    rfl
  map_mul' a b := by
    change (evaluate (a.val.1 * b.val.1) (a.val.2 * b.val.2)).comp (ChainCycles p f).subtype = _
    rw [evaluate_mul]
    rfl

theorem ker_onCycles : (onCycles p f).ker = boundaries p f := by
  refine Subgroup.ext fun a => ?_
  rw [← QuotientGroup.eq_one_iff (N := boundaries p f)]
  change onCycles p f a = 1 ↔ classOf p f a = 1
  rw [classOf_eq_one_iff_evaluate]
  exact ⟨fun h x => DFunLike.congr_fun h x,fun h => MonoidHom.ext h⟩

/-- Evaluation of a degree-one class as a character of total Weil cycles. -/
def pairing : H1 p f →* (ChainCycles p f →* ℂˣ) :=
  QuotientGroup.lift (boundaries p f) (onCycles p f) (ker_onCycles p f).ge

theorem pairing_classOf (a : cycles p f) (x : ChainCycles p f) :
    pairing p f (classOf p f a) x = evaluate a.val.1 a.val.2 x.val := rfl

theorem pairing_injective : Function.Injective (pairing p f) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr (ker_onCycles p f).symm

theorem eq_one_iff_pairing (c : H1 p f) : c = 1 ↔ ∀ x, pairing p f c x = 1 := by
  constructor
  · rintro rfl x
    rw [map_one]
    rfl
  · intro h
    apply pairing_injective p f
    rw [map_one]
    exact MonoidHom.ext h

omit [TopologicalSpace W] in
theorem bar_cycle (w : W) {x : Lattice S} (h : rightAction p S w x = x) :
    bar w x ∈ ChainCycles p f := by
  change differential₁ p f _ = 1
  rw [differential₁_bar, h]
  exact inv_mul_cancel _

omit [TopologicalSpace W] in
theorem vertex_cycle {y : Lattice R} (h : push f y = 1) : vertex y ∈ ChainCycles p f :=
  (differential₁_vertex p f y).trans h

theorem pairing_bar (a : cycles p f) (w : W) {x : Lattice S} (h : rightAction p S w x = x) :
    pairing p f (classOf p f a) ⟨bar w x, bar_cycle p f w h⟩ = a.val.1 w x :=
  evaluate_bar _ _ _ _

theorem pairing_vertex (a : cycles p f) {y : Lattice R} (h : push f y = 1) :
    pairing p f (classOf p f a) ⟨vertex y, vertex_cycle p f h⟩ = a.val.2 y :=
  evaluate_vertex _ _ _

end TorusDual

end Langlands.Stabilization.TwistedElliptic
