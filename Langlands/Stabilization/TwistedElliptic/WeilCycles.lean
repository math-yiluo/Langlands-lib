import Langlands.Stabilization.TwistedElliptic.MarkedChains
import Langlands.Stabilization.TwistedElliptic.WeilTransfer
import Langlands.Stabilization.TwistedElliptic.PairTateElliptic

/-! # The total Weil cycle at a splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace WeilChain

variable {W X Y H G : Type*} [AddCommGroup X] [AddCommGroup Y] [CommGroup H] [CommGroup G]
  (d : Chains W X Y →* H)

theorem on_cycle (a : W → Multiplicative X →* G) (s : G →* G) (φ : H →* G)
    (h : ∀ w x, s (a w x) * φ (d (bar w x)) = a w x) (z : d.ker) :
    s (evaluate a 1 z.val) = φ (d (vertex z.val.2)) * evaluate a 1 z.val := by
  let e := evaluate a (1 : Multiplicative Y →* G)
  have he : s.comp e * φ.comp d = evaluate a ((φ.comp d).comp (MonoidHom.inr _ _)) := by
    apply WeilChain.ext
    · intro w x
      simp only [e, MonoidHom.mul_apply, MonoidHom.comp_apply, evaluate_bar]
      exact h w x
    · intro y
      simp only [e, MonoidHom.mul_apply, MonoidHom.comp_apply, evaluate_vertex,
        MonoidHom.one_apply, map_one, one_mul]
      rfl
  have h1 := DFunLike.congr_fun he z.val
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    show d z.val = 1 from z.property, map_one, mul_one] at h1
  refine h1.trans ?_
  rw [evaluate, evaluate, MonoidHom.coprod_apply, MonoidHom.coprod_apply,
    MonoidHom.one_apply, mul_one, mul_comm]
  rfl

theorem kills_vertex (φ : H →* G) (h : ∀ w x, φ (d (bar w x)) = 1) (z : d.ker) :
    φ (d (vertex z.val.2)) = 1 := by
  have he := on_cycle d 1 (MonoidHom.id _) φ (by intro w x; rw [h, mul_one]; rfl) z
  exact mul_right_cancel (he.symm.trans (one_mul _).symm)

end WeilChain

namespace TorusClass.AtLevel

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E)

omit [NumberField F] in
/-- Write a geometric cocharacter at a splitting level. -/
def finiteLattice : Lattice T ≃* Multiplicative (latRep F T E) :=
  (TorusShaLattice.latticeEquiv E.1 T ht).symm.toMultiplicative

omit [NumberField F] in
theorem finite_push (x : Lattice S) :
    (finiteLattice E ht (push f x)).toAdd = post f E (finiteLattice E hs x).toAdd := by
  apply (TorusShaLattice.latticeEquiv E.1 T ht).injective
  change (TorusShaLattice.latticeEquiv E.1 T ht)
    ((TorusShaLattice.latticeEquiv E.1 T ht).symm (push f x).toAdd) = _
  rw [AddEquiv.apply_symm_apply]
  refine Eq.trans ?_ (extend_post f E (finiteLattice E hs x).toAdd).symm
  exact congrArg (cocharacterMap f)
    ((TorusShaLattice.latticeEquiv E.1 S hs).apply_symm_apply x.toAdd).symm

variable {W : Type*} [Group W] (p : W →* Gal F)

omit [NumberField F] in
theorem finite_action (w : W) (x : Lattice T) :
    (finiteLattice E ht (rightAction p T w x)).toAdd =
      (latRep F T E).ρ (resE F E (p w))⁻¹ (finiteLattice E ht x).toAdd := by
  rw [← map_inv]
  apply (TorusShaLattice.latticeEquiv E.1 T ht).injective
  refine Eq.trans ?_ (TorusShaLattice.latticeEquiv_galois E.1 T ht (p w)⁻¹
    (finiteLattice E ht x).toAdd).symm
  let e := TorusShaLattice.latticeEquiv E.1 T ht
  change e (e.symm _) = Adelic.latticeAction T (p w)⁻¹ (e (e.symm _))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rfl

def normHom : Lattice T →* Multiplicative (latRep F T E) :=
  (AddMonoidHom.toMultiplicative
    (AddMonoidHom.mk' (norm (T := T) E) (norm_add E))).comp (finiteLattice E ht).toMonoidHom

omit [NumberField F] in
theorem norm_action (x : latRep F T E) (g : Gal(E/F)) :
    norm E ((latRep F T E).ρ g x) = norm E x := by
  unfold norm
  simp only [← LinearMap.comp_apply, ← Rep.ρ_mul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun t => (latRep F T E).ρ t x)

include ht in
omit [NumberField F] in
theorem norm_vertex (z : ChainCycles p f) :
    post f E (norm E (finiteLattice E hs z.val.2).toAdd) = 0 := by
  rw [post_norm, ← finite_push f E hs ht z.val.2]
  have hz := kills_vertex (differential₁ p f) (normHom E ht) (by
    intro w x
    rw [differential₁_bar, map_mul, map_inv]
    apply inv_mul_eq_one.mpr
    apply Multiplicative.toAdd.injective
    change norm E (finiteLattice E ht x).toAdd =
      norm E (finiteLattice E ht (rightAction p T w x)).toAdd
    rw [finite_action, norm_action]) z
  rw [differential₁_vertex] at hz
  exact congrArg Multiplicative.toAdd hz

def tateAt (σ : Gal F) : Lattice T →* TorusAdeleQuotient F T :=
  MonoidHom.mk' (fun x => one E ht c.toCocycle₂ (finiteLattice E ht x).toAdd σ) (by
    intro x y
    rw [map_mul, toAdd_mul, one_add, Pi.mul_apply])

variable (q : W →* c.Extension) (hq : ∀ w, (q w).right = resE F E (p w))

def barAt (w : W) : Lattice T →* TorusAdeleQuotient F T :=
  (barValue E ht c (q w)).comp (finiteLattice E ht).toMonoidHom

include hq in
theorem transfer_action (z : ChainCycles p f) (σ : Gal F) :
    σ • evaluate (barAt E ht c q) 1 z.val =
      coeffMap f (tateAt E hs c σ z.val.2) * evaluate (barAt E ht c q) 1 z.val := by
  have hv : tateAt E ht c σ (differential₁ p f (vertex z.val.2)) =
      coeffMap f (tateAt E hs c σ z.val.2) := by
    rw [differential₁_vertex]
    change one E ht c.toCocycle₂ (finiteLattice E ht (push f z.val.2)).toAdd σ = _
    rw [finite_push f E hs ht]
    exact (one_map f E hs ht c.toCocycle₂ _ _).symm
  rw [← hv]
  refine on_cycle (differential₁ p f) (barAt E ht c q)
    (MulDistribMulAction.toMonoidHom (TorusAdeleQuotient F T) σ) (tateAt E ht c σ) ?_ z
  intro w x
  rw [differential₁_bar, map_mul, map_inv, mul_comm (_⁻¹), ← mul_assoc,
    mul_inv_eq_iff_eq_mul]
  have h := barValue_action E ht c (q w) (finiteLattice E ht x).toAdd σ
  rw [hq, ← finite_action] at h
  exact h

theorem tateAt_cocycle (x : Lattice T) (hx : norm E (finiteLattice E ht x).toAdd = 0)
    (σ τ : Gal F) : σ • tateAt E ht c τ x * tateAt E ht c σ x = tateAt E ht c (σ*τ) x := by
  have h := one_boundary E ht c.toCocycle₂ (finiteLattice E ht x).toAdd σ τ
  rw [hx] at h
  simp only [two, TensorProduct.tmul_zero, map_zero, toMul_zero, one_mul] at h
  exact h

variable {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "Z" => ChainCycles p (T₀.R.r ≫ T₀.R.v)

include hv h in
theorem vertex_zero (z : Z) : norm E (finiteLattice E hr z.val.2).toAdd = 0 := by
  let y := norm E (finiteLattice E hr z.val.2).toAdd
  let e := TorusShaLattice.latticeEquiv E.1 T₀.R.Tsc hr
  apply e.injective
  refine Eq.trans ?_ e.map_zero.symm
  refine h.fixed_kernel_zero (R := T₀.R) (Iso.refl _) (Iso.refl _) (by simp) (e y) ?_ ?_
  · intro σ
    have he := TorusShaLattice.latticeEquiv_galois E.1 T₀.R.Tsc hr σ y
    unfold y at he
    exact he.symm.trans (congrArg e (norm_invariant E _ _))
  · refine (extend_post (T₀.R.r ≫ T₀.R.v) E y).symm.trans ?_
    unfold y
    exact (congrArg (extend (T := T₀.R.V) E)
      (norm_vertex _ E hr hv p z)).trans (extend (T := T₀.R.V) E).map_zero

/-- A transfer at one finite level, taking values in the actual total
cycles of the torus resolution. -/
def transferCycle (z : Z) : T₀.R.tori.classes.cycles := by
  refine ⟨(1, (fun σ => tateAt E hr c σ z.val.2), evaluate (barAt E hv c q) 1 z.val), ?_⟩
  refine ⟨IsLocallyConstant.one, one_lc E hr c.toCocycle₂ (finiteLattice E hr z.val.2).toAdd,
    fun σ τ υ => ?_, fun σ τ => ?_, fun σ => ?_⟩
  · simp
  · simp only [Pi.one_apply, map_one, one_mul]
    exact tateAt_cocycle E hr c z.val.2 (vertex_zero E p T₀ h hr hv z) σ τ
  · exact transfer_action (T₀.R.r ≫ T₀.R.v) E hr hv c p q hq z σ

/-- Evaluation of all transferred cycles in degree zero. -/
def transfer : Z →* T₀.R.ClassH0 :=
  T₀.R.tori.classes.classOf.comp (MonoidHom.mk' (transferCycle E c p q hq T₀ h hr hv)
    (by
      intro x y
      apply Subtype.ext
      refine Prod.ext (one_mul _).symm (Prod.ext (funext fun σ => ?_) ?_)
      · exact map_mul (tateAt E hr c σ) x.val.2 y.val.2
      · exact map_mul (evaluate (barAt E hv c q) 1) x.val y.val))

end TorusClass.AtLevel

end Langlands.Stabilization.TwistedElliptic
