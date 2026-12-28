import Langlands.Stabilization.TwistedElliptic.WeilRelations
import Langlands.Stabilization.TwistedElliptic.WeilFixed

/-! # Characters of total Weil cycles and dual classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global TorusDual WeilChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace WeilChain

variable {W X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

private theorem coordinates (φ : Chains W X Y →* ℂˣ) :
    ∃ (a : W → Multiplicative X →* ℂˣ) (b : Multiplicative Y →* ℂˣ), evaluate a b = φ := by
  let j (w : W) : Multiplicative X →* Chains W X Y :=
    (MonoidHom.inl _ _).comp (Finsupp.singleAddHom w).toMultiplicative
  refine ⟨fun w => φ.comp (j w), φ.comp (MonoidHom.inr _ _), WeilChain.ext ?_ ?_⟩
  · intro w x
    rw [evaluate_bar]
    rfl
  · intro y
    rw [evaluate_vertex]
    rfl

end WeilChain

variable {F : Type} [Field F] {W : Type*} [Group W] [TopologicalSpace W]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

namespace TorusDual

variable (p : W →* Gal F) (f : S.toGrp ⟶ T.toGrp) (χ : ChainCycles p f →* ℂˣ)

/-- A local test using only single bars that are cycles near the identity. -/
def RegularBars : Prop :=
  ∀ x : Lattice T, ∃ b : W → ℂˣ, ContinuousAt b 1 ∧
    ∀ᶠ w in 𝓝 (1 : W), ∃ h : rightAction p T w x = x,
      χ ⟨bar w x, bar_cycle p f w h⟩ = b w

omit [TopologicalSpace W] in
private theorem coordinate_extension :
    ∃ (a : W → Points T) (b : Points S), ∀ z : ChainCycles p f,
      evaluate a b z.val = χ z := by
  obtain ⟨φ,hφ⟩ := Langlands.Topology.exists_complex_character_extension
    (ChainCycles p f).subtype Subtype.val_injective χ
  obtain ⟨a,b,rfl⟩ := WeilChain.coordinates φ
  exact ⟨a,b,fun z => DFunLike.congr_fun hφ z⟩

private theorem continuous_coordinates [IsTopologicalGroup W] (a : W → Points T)
    (ha : ∀ v w x, a (v*w) x = a v x * a w (rightAction p T v x))
    (hc : ∀ x, ContinuousAt (fun w => a w x) 1) (x : Lattice T) :
    Continuous fun w => a w x := by
  rw [continuous_iff_continuousAt]
  intro v
  have h : ContinuousAt (fun w => a (v⁻¹ * w) (rightAction p T v x)) v :=
    (show ContinuousAt (fun w => a w (rightAction p T v x)) (v⁻¹ * v) by
      rw [inv_mul_cancel]; exact hc _).comp (continuous_const.mul continuous_id).continuousAt
  have he : (fun w => a w x) = (fun w => a v x * a (v⁻¹ * w) (rightAction p T v x)) := by
    funext w
    rw [← ha, mul_inv_cancel_left]
  rw [he]
  exact continuousAt_const.mul h

/-- The bar relations plus continuity at one give a unique continuous dual class. -/
theorem existsUnique_of_relations [IsTopologicalGroup W] (hr : RegularBars p f χ)
    (hm : ∀ w v x, χ (productRelation p f w v x) = 1)
    (hd : ∀ w y, χ (pushRelation p f w y) = 1) :
    ∃! u : H1 p f, pairing p f u = χ := by
  obtain ⟨a,b,he⟩ := coordinate_extension p f χ
  have ha (w v : W) (x : Lattice T) : a (w*v) x = a w x * a v (rightAction p T w x) := by
    have e := (he _).trans (hm w v x)
    change evaluate a b (bar (w*v) x / (bar w x * bar v (rightAction p T w x))) = 1 at e
    rwa [map_div, map_mul, evaluate_bar, evaluate_bar, evaluate_bar, div_eq_one] at e
  have hb (w : W) (y : Lattice S) : a w (push f y) = (b y)⁻¹ * b (rightAction p S w y) := by
    have e := (he _).trans (hd w y)
    change evaluate a b (bar w (push f y) * vertex (y / rightAction p S w y)) = 1 at e
    rw [map_mul, evaluate_bar, evaluate_vertex, map_div] at e
    rw [← div_eq_inv_mul]
    exact (mul_eq_one_iff_eq_inv.mp e).trans (inv_div _ _)
  have hc (x : Lattice T) : ContinuousAt (fun w => a w x) 1 := by
    obtain ⟨g,hg,hx⟩ := hr x
    apply hg.congr
    filter_upwards [hx] with w hw
    obtain ⟨h,hh⟩ := hw
    exact hh.symm.trans ((he _).symm.trans (evaluate_bar _ _ _ _))
  have hz : (a,b) ∈ cycles p f :=
    ⟨continuous_coordinates p a ha hc,fun w v => MonoidHom.ext (ha w v),
      fun w => MonoidHom.ext (hb w)⟩
  have hu : pairing p f (classOf p f ⟨(a,b),hz⟩) = χ := MonoidHom.ext he
  exact ⟨_, hu, fun _ hv => pairing_injective p f (hv.trans hu.symm)⟩

theorem mem_range_pairing_iff [NumberField F] [IsTopologicalGroup W]
    (hp : Continuous p) (ht : IsTorus T.toGrp) :
    χ ∈ (pairing p f).range ↔ RegularBars p f χ ∧
      (∀ w v x, χ (productRelation p f w v x) = 1) ∧
      (∀ w y, χ (pushRelation p f w y) = 1) := by
  refine ⟨?_, fun h => (existsUnique_of_relations p f χ h.1 h.2.1 h.2.2).exists⟩
  rintro ⟨u,rfl⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
  have ha : (weilComplex p f).IsCycle a.val := a.property
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨fun w => a.val.1 w x,(ha.1 x).continuousAt,?_⟩
    have hl := Endoscopy.LocalDuality.isLocallyConstant_torusAction F (AlgebraicClosure F) T ht
    have hc := hl.comp_continuous hp.inv
    rw [IsLocallyConstant.iff_eventually_eq] at hc
    filter_upwards [hc 1] with w hw
    have h : rightAction p T w x = x := by
      change Adelic.latticeAction T (p w)⁻¹ = Adelic.latticeAction T (p 1)⁻¹ at hw
      change ofAdd (Adelic.latticeAction T (p w)⁻¹ x.toAdd) = x
      rw [hw, map_one, inv_one, map_one]
      rfl
    exact ⟨h,pairing_bar p f a w h⟩
  · intro w v x
    refine (pairing_classOf p f a (productRelation p f w v x)).trans ?_
    dsimp only [productRelation]
    rw [map_div, map_mul, evaluate_bar, evaluate_bar, evaluate_bar, div_eq_one]
    exact DFunLike.congr_fun (ha.2.1 w v) x
  · intro w y
    refine (pairing_classOf p f a (pushRelation p f w y)).trans ?_
    dsimp only [pushRelation]
    rw [map_mul, evaluate_bar, evaluate_vertex, map_div, mul_eq_one_iff_eq_inv,
      inv_div, div_eq_inv_mul]
    exact DFunLike.congr_fun (ha.2.2 w) y

end TorusDual

namespace TorusClass.AtLevel

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable [NumberField F] [IsTopologicalGroup W]
  (E : Level F) (c : RelativeIdeleCocycle F E) (p : W →* Gal F)
  (q : W →* c.Extension) (hq : ∀ w, (q w).right = resE F E (p w))
  {L : QuasiSplitChart F} (T₀ : EndoscopicTorus L) (h : T₀.Elliptic)
  (hr : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.Tsc).toGrp)
  (hv : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T₀.R.V).toGrp)

local notation "f₀" => T₀.R.r ≫ T₀.R.v
local notation "tr₀" => transfer E c p q hq T₀ h hr hv

theorem existsUnique_dualClass (χ : T₀.R.ClassH0 →* ℂˣ)
    (hχ : RegularBars p f₀ (χ.comp tr₀)) :
    ∃! u : H1 p f₀, pairing p f₀ u = χ.comp tr₀ := by
  apply existsUnique_of_relations p f₀ _ hχ
  · intro w v x
    rw [MonoidHom.comp_apply, transfer_productRelation, map_one]
  · intro w y
    rw [MonoidHom.comp_apply, transfer_pushRelation, map_one]

/-- The dual parameter determined by the transferred character. -/
def dualClass (χ : T₀.R.ClassH0 →* ℂˣ) (hχ : RegularBars p f₀ (χ.comp tr₀)) : H1 p f₀ :=
  (existsUnique_dualClass E c p q hq T₀ h hr hv χ hχ).choose

theorem pairing_dualClass (χ : T₀.R.ClassH0 →* ℂˣ) (hχ : RegularBars p f₀ (χ.comp tr₀)) :
    pairing p f₀ (dualClass E c p q hq T₀ h hr hv χ hχ) = χ.comp tr₀ :=
  (existsUnique_dualClass E c p q hq T₀ h hr hv χ hχ).choose_spec.1

theorem dualClass_eq_iff (hc : c.cohomologyClass = arithmeticClasses F E)
    (hsur : Function.Surjective q) (χ ψ : T₀.R.ClassH0 →* ℂˣ)
    (hχ : RegularBars p f₀ (χ.comp tr₀)) (hψ : RegularBars p f₀ (ψ.comp tr₀)) :
    dualClass E c p q hq T₀ h hr hv χ hχ = dualClass E c p q hq T₀ h hr hv ψ hψ ↔ χ = ψ := by
  refine ⟨fun he => ?_, by rintro rfl; rfl⟩
  have e := congrArg (pairing p f₀) he
  rw [pairing_dualClass, pairing_dualClass] at e
  refine MonoidHom.ext fun t => ?_
  obtain ⟨z,rfl⟩ := transfer_surjective E c hc p q hq hsur T₀ h hr hv t
  exact DFunLike.congr_fun e z

end TorusClass.AtLevel
end Langlands.Stabilization.TwistedElliptic
