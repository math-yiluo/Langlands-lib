import Langlands.Stabilization.TwistedElliptic.WeilCycles

/-! # Lifting the degree-one component of an adelic class -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain
open TwistedConjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace CoeffComplex

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ)

/-- The fixed subgroup of the degree-zero coefficient group. -/
def fixedLast : Subgroup D.C where
  carrier := {x | ∀ σ, D.γ σ x = x}
  one_mem' _ := map_one _
  mul_mem' {x y} hx hy σ := (map_mul _ x y).trans (congrArg₂ (· * ·) (hx σ) (hy σ))
  inv_mem' {x} hx σ := (map_inv _ x).trans (congrArg Inv.inv (hx σ))

def fixedEdge : D.fixedLast →* D.H0 :=
  D.edge D.fixedLast.subtype (fun σ x => x.property σ)

private theorem fixed_ratio {G : Type*} [CommGroup G] (a b d x y : G) :
    (b⁻¹ * a * d * x) / (a * y) / d = x / y / b := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (a * a⁻¹) * (d * d⁻¹) * (x * y⁻¹ * b⁻¹) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by simp

theorem decompose (hA : ∀ x : D.A, x = 1) (z w : D.cycles) (b : D.B)
    (hb : ∀ σ, z.val.2.1 σ = b⁻¹ * w.val.2.1 σ * D.β σ b) :
    ∃ t : D.fixedLast, D.classOf z = D.classOf w * D.fixedEdge t := by
  let v := z.val.2.2 / w.val.2.2 / D.g b
  have hv : v ∈ D.fixedLast := by
    intro σ
    have hz : D.IsCycle z.val := z.property
    have hw : D.IsCycle w.val := w.property
    unfold v
    rw [map_div, map_div, hz.2.2.2.2, hw.2.2.2.2, ← D.naturalG, hb, map_mul, map_mul, map_inv]
    exact fixed_ratio _ _ _ _ _
  refine ⟨⟨v,hv⟩,?_⟩
  let t := (⟨(1,1,v), IsLocallyConstant.one,IsLocallyConstant.one,by simp,by simp,
    fun σ => by simp only [Pi.one_apply, map_one, one_mul]; exact hv σ⟩ : D.cycles)
  change D.classOf z = D.classOf w * D.classOf t
  rw [← map_mul]
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ∃ a, D.boundary a = z.val / (w.val * t.val)
  refine ⟨(1,b),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext p
    exact (hA _).trans (hA _).symm
  · funext σ
    change D.f 1 * D.β σ b / b = z.val.2.1 σ / (w.val.2.1 σ * 1)
    rw [hb, map_one, one_mul, mul_one, eq_div_iff_mul_eq', div_eq_mul_inv]
    ac_rfl
  · change D.g b = z.val.2.2 / (w.val.2.2 * v)
    unfold v
    rw [eq_div_iff_mul_eq', mul_left_comm]
    simp

end CoeffComplex

namespace TorusClass.AtLevel

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)
  (E : Level F)
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj S).toGrp)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E) (hc : c.cohomologyClass = arithmeticClasses F E)
  {W : Type*} [Group W] (p : W →* Gal F)
  (hp : Function.Surjective ((resE F E).comp p))

include hp in
omit [NumberField F] in
private theorem lift_zero (t : Lattice T)
    (h : coinv (T := T) E (finiteLattice E ht t).toAdd = 0) :
    ∃ a : Chains W (Adelic.X T) (Adelic.X S), a.2 = 1 ∧ differential₁ p f a = t := by
  let d := ((finiteLattice E ht).toMonoidHom.comp (differential₁ p f)).comp
    (MonoidHom.inl (Multiplicative (W →₀ Adelic.X T)) (Lattice S))
  let l := (MonoidHom.toAdditiveRight d).toIntLinearMap
  have hn : Coinvariants.ker (integralAction (latRep F T E)) ≤ l.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,x⟩,rfl⟩
    obtain ⟨w,hw⟩ := hp g⁻¹
    let b := (finiteLattice E ht).symm (ofAdd x)
    refine ⟨(bar (Y := Adelic.X S) w b).1.toAdd, ?_⟩
    change (finiteLattice E ht (differential₁ p f (bar w b))).toAdd =
      (latRep F T E).ρ g x - x
    change resE F E (p w) = g⁻¹ at hw
    rw [differential₁_bar, map_mul, toAdd_mul, map_inv, toAdd_inv,
      finite_action, hw, inv_inv, show finiteLattice E ht b = ofAdd x from
        (finiteLattice E ht).apply_symm_apply _, toAdd_ofAdd, sub_eq_add_neg, add_comm]
  obtain ⟨a,ha⟩ := hn ((Coinvariants.mk_eq_zero _).mp h)
  refine ⟨(ofAdd a,1), rfl, (finiteLattice E ht).injective (toAdd.injective ha)⟩

include hp ht in
omit [NumberField F] in
theorem lift_vertex (x : latRep F S E) (hx : coinv (T := T) E (post f E x) = 0) :
    ∃ z : ChainCycles p f, (finiteLattice E hs z.val.2).toAdd = x := by
  let y := (finiteLattice E hs).symm (ofAdd x)
  have hy : finiteLattice E hs y = ofAdd x := (finiteLattice E hs).apply_symm_apply _
  have ht' : coinv (T := T) E (finiteLattice E ht (push f y)).toAdd = 0 := by
    rw [finite_push f E hs ht, hy, toAdd_ofAdd, hx]
  obtain ⟨a,ha,he⟩ := lift_zero f E ht p hp _ ht'
  refine ⟨⟨a⁻¹ * vertex y, ?_⟩,?_⟩
  · change differential₁ p f _ = 1
    rw [map_mul, map_inv, he, differential₁_vertex]
    exact inv_mul_cancel _
  · change (finiteLattice E hs (a.2⁻¹ * y)).toAdd = x
    rw [ha, inv_one, one_mul, hy, toAdd_ofAdd]

include hc in
theorem normZeroClass_rep (hT : IsTorus T.toGrp) (x : latRep F T E) (hx : norm E x = 0) :
    ∃ (z : Cocycle (Gal F) (TorusAdeleQuotient F T)) (hz : IsLocallyConstant z.val),
      lcClass z hz = normZeroClass hT E ht x hx ∧ z.val = one E ht c.toCocycle₂ x := by
  choose b hb using fun p => QuotientGroup.mk_surjective (c p)
  obtain ⟨-, z, hz, hzξ, hzσ⟩ := levelDuality_witness F T E ht c hc b hb
    ⟨_, mk_mem_torsion F T E x hx⟩ x rfl
  refine ⟨z,hz,?_,?_⟩
  · rw [normZeroClass, tate_at]
    exact hzξ
  · funext σ
    rw [one, evalTensor_normZeroCochain F T E ht c b hb, hzσ]
    rfl

include hp ht hc in
theorem lifts_kernel (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (a : TorusAdeleH1 F S) (ha : mapOne f a = 1) :
    ∃ z : ChainCycles p f, ∃ (u : Cocycle (Gal F) (TorusAdeleQuotient F S))
      (hu : IsLocallyConstant u.val), lcClass u hu = a ∧
        ∀ σ, u.val σ = tateAt E hs c σ z.val.2 := by
  obtain ⟨x,hx,rfl⟩ := normZeroClass_surj hS E hs a
  have h0 : norm E (0 : latRep F T E) = 0 := by simp [norm]
  have hn : normZeroClass hT E ht 0 h0 = 1 := by
    have ht0 : (⟨_, mk_mem_torsion F T E 0 h0⟩ : levelTorsion F T E) = 0 :=
      Subtype.ext (map_zero _)
    rw [normZeroClass, ht0, map_zero, ofAdd_zero, map_one]
  rw [normZeroClass_natural f hS hT E hs ht, ← hn] at ha
  have he := normZeroClass_inj hT E ht _ _ _ _ ha
  rw [map_zero] at he
  obtain ⟨z,hz⟩ := lift_vertex f E hs ht p hp _ he
  obtain ⟨u,hu,ha',hu'⟩ := normZeroClass_rep E hs c hc hS x hx
  refine ⟨z,u,hu,ha',fun σ => ?_⟩
  rw [hu', ← hz]
  rfl

variable {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)
  (q : W →* c.Extension) (hq : ∀ w, (q w).right = resE F E (p w))

include hp hc in
theorem transfer_decomposition (a : T₀.R.ClassH0) :
    ∃ z t, a = transfer E c p q hq T₀ h hr hv z * T₀.R.tori.classes.fixedEdge t := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective a
  have hu : T₀.R.tori.classes.IsCycle u.val := u.property
  let b : Cocycle (Gal F) (TorusAdeleQuotient F T₀.R.Tsc) := ⟨u.val.2.1, fun σ τ => by
    have he := hu.2.2.2.1 σ τ
    rw [T₀.trivial_classes (u.val.1 (σ,τ)), map_one, one_mul, mul_comm] at he
    exact he.symm⟩
  have hb : IsLocallyConstant b.val := hu.2.1
  have hk : mapOne (T₀.R.r ≫ T₀.R.v) (lcClass b hb) = 1 := by
    symm
    refine Subtype.ext (Quotient.sound ⟨u.val.2.2, fun σ => ?_⟩)
    change T₀.R.tori.classes.g (u.val.2.1 σ) =
      u.val.2.2⁻¹ * 1 * T₀.R.tori.classes.γ σ u.val.2.2
    rw [hu.2.2.2.2, mul_one, mul_comm _ u.val.2.2, inv_mul_cancel_left]
  obtain ⟨z,v,hv',he,he'⟩ := lifts_kernel (T₀.R.r ≫ T₀.R.v) E hr hv c hc p hp
    T₀.R.maxTsc.1 T₀.R.torusV _ hk
  obtain ⟨y,hy⟩ := Quotient.exact (congrArg Subtype.val he)
  refine ⟨z,T₀.R.tori.classes.decompose T₀.trivial_classes u
    (transferCycle E c p q hq T₀ h hr hv z) y (fun σ => ?_)⟩
  have hσ := hy σ
  rw [he' σ] at hσ
  exact hσ

include hp hc in
theorem transfer_surjective_iff :
    Function.Surjective (transfer E c p q hq T₀ h hr hv) ↔
      ∀ t, T₀.R.tori.classes.fixedEdge t ∈ (transfer E c p q hq T₀ h hr hv).range := by
  refine ⟨fun he _ => he _,fun he a => ?_⟩
  obtain ⟨z,t,rfl⟩ := transfer_decomposition E c hc p hp T₀ h hr hv q hq a
  obtain ⟨w,hw⟩ := he t
  exact ⟨z * w, by rw [map_mul, hw]⟩

end TorusClass.AtLevel
end Langlands.Stabilization.TwistedElliptic
