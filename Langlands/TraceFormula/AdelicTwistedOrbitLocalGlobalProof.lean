import Langlands.TraceFormula.AdelicTwistedOrbitLocalGlobal
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Langlands.Global.AdelicLocalDensity

/-! Finite approximation and replacement of exceptional coordinates in twisted orbits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

section Aux

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] (τ : Aut G)

local notation "A" => AdelicGroupPoints k G
local notation "θ" => adelicAut k τ
local notation "π" => atPlace k G
local notation "σ" => fun v => G.affinePointsTarget τ.asIso.hom (placeCompletion k v)

omit [IsAffine G.X.left] in
/-- The projections intertwine twisted conjugation. -/
theorem atPlace_adelicTwistedConj (v : Place k) (a x : A) :
    π v (twistedConj θ a x) = twistedConj ((σ) v) (π v a) (π v x) := by
  simp only [twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map]

private local instance : DecidableEq (Place k) := Classical.decEq _

private theorem conjugator_patch (s : Finset (Place k)) (x y b : A)
    (h : ∀ v, IsTwistedConjugate ⊤ ((σ) v) (π v x) (π v y)) :
    ∃ a : A, ∀ v, π v (twistedConj θ a x) =
      if v ∈ s then π v y else π v (twistedConj θ b x) := by
  classical
  choose c _ hc using h
  obtain ⟨d, hd⟩ := exists_atPlace_eq_of_eventually_one k G
    (fun v => if v ∈ s then c v * (π v b)⁻¹ else 1)
    (s.eventually_cofinite_notMem.mono fun v hv => ite_eq_right hv)
  refine ⟨d * b, fun v => ?_⟩
  rw [atPlace_adelicTwistedConj, map_mul, hd, atPlace_adelicTwistedConj]
  by_cases hv : v ∈ s
  · rw [ite_eq_left hv, inv_mul_cancel_right, ite_eq_left hv]
    exact hc v
  · rw [ite_eq_right hv, one_mul, ite_eq_right hv]

private theorem closed_orbit_mem (z y : A) (hz : IsClosed (TwistedOrbit θ z))
    (h : ∀ v, IsTwistedConjugate ⊤ ((σ) v) (π v z) (π v y)) :
    y ∈ TwistedOrbit θ z := by
  classical
  have ht : Tendsto (fun s => truncate k G s (y * z⁻¹) * z) atTop (𝓝 y) := by
    simpa only [inv_mul_cancel_right] using (tendsto_truncate k G (y * z⁻¹)).mul_const z
  apply hz.mem_of_tendsto ht
  filter_upwards with s
  obtain ⟨a, ha⟩ := conjugator_patch k G τ s z y 1 h
  refine ⟨a, ext_atPlace k G fun v => ?_⟩
  rw [ha, twistedConj_one, map_mul, atPlace_truncate, map_mul, map_inv]
  split <;> simp only [one_mul, inv_mul_cancel_right]

private theorem truncate_continuous (s : Finset (Place k)) : Continuous (truncate k G s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [show truncate k G ∅ = fun _ => 1 from funext (truncate_empty k G)]
      using (continuous_const : Continuous (fun _ : A => (1 : A)))
  | @insert v s hv ih =>
    rw [show truncate k G (insert v s) = fun g => ofPlace k G v (π v g) * truncate k G s g
      from funext fun g => truncate_insert k G s g v hv]
    exact ((continuous_ofPlace k G v).comp (π v).continuous).mul ih

end Aux

/-- Patching the reference orbit on `s` reduces the assertion outside `s` to
closedness. The remaining local conjugators can be inserted independently. -/
theorem adelicTwistedOrbitLocalGlobal : AdelicTwistedOrbitLocalGlobal := by
  classical
  intro k _ _ G _ τ z x s hz hx
  let p : AdelicGroupPoints k G → AdelicGroupPoints k G := fun y => truncate k G s (z * y⁻¹) * y
  have hp : Continuous p := ((truncate_continuous k G s).comp
    (continuous_const.mul continuous_id.inv)).mul continuous_id
  have he (y : AdelicGroupPoints k G) (v : Place k) : atPlace k G v (p y) =
      if v ∈ s then atPlace k G v z else atPlace k G v y := by
    unfold p
    rw [map_mul, atPlace_truncate, map_mul, map_inv]
    split <;> simp only [one_mul, inv_mul_cancel_right]
  have away (y : AdelicGroupPoints k G) : p y ∈ TwistedOrbit (adelicAut k τ) z ↔
      ∀ v ∉ s, IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k v))
        (atPlace k G v x) (atPlace k G v y) := by
    constructor
    · rintro ⟨a, ha⟩ v hv
      refine (hx v hv).symm.trans ⟨atPlace k G v a, trivial, ?_⟩
      change twistedConj (G.affinePointsTarget τ.asIso.hom (placeCompletion k v))
        (atPlace k G v a) (atPlace k G v z) = _
      change twistedConj (adelicAut k τ) a z = p y at ha
      rw [← atPlace_adelicTwistedConj, ha, he, ite_eq_right hv]
    · intro hy
      apply closed_orbit_mem k G τ z _ hz
      intro v
      rw [he]
      split
      · exact ⟨1, trivial, twistedConj_one _ _⟩
      · next hv => exact (hx v hv).trans (hy v hv)
  have hpx : p x ∈ TwistedOrbit (adelicAut k τ) z :=
    (away x).mpr fun _ _ => ⟨1, trivial, twistedConj_one _ _⟩
  have mem (y : AdelicGroupPoints k G) : y ∈ TwistedOrbit (adelicAut k τ) x ↔
      ∀ v, IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k v))
        (atPlace k G v x) (atPlace k G v y) := by
    constructor
    · rintro ⟨a, rfl⟩ v
      exact ⟨atPlace k G v a, trivial, (atPlace_adelicTwistedConj k G τ v a x).symm⟩
    intro hy
    obtain ⟨a, ha⟩ := hpx
    obtain ⟨b, hb⟩ := (away y).mpr fun v _ => hy v
    have hab : twistedConj (adelicAut k τ) (a⁻¹ * b) (p x) = p y := by
      rw [← ha, twistedConj_mul, mul_inv_cancel_left]
      exact hb
    obtain ⟨c, hc⟩ := conjugator_patch k G τ s x y (a⁻¹ * b) hy
    refine ⟨c, ext_atPlace k G fun v => ?_⟩
    rw [hc]
    split
    · rfl
    · next hv =>
      have h := congrArg (atPlace k G v) hab
      rw [atPlace_adelicTwistedConj, he, ite_eq_right hv, he, ite_eq_right hv] at h
      rw [atPlace_adelicTwistedConj, h]
  refine ⟨mem, ?_⟩
  intro hs
  let L := fun v => Set.range fun a : PlaceGroupPoints k G v =>
    twistedConj (G.affinePointsTarget τ.asIso.hom (placeCompletion k v)) a (atPlace k G v x)
  have hset : TwistedOrbit (adelicAut k τ) x =
      (p ⁻¹' TwistedOrbit (adelicAut k τ) z) ∩ ⋂ v ∈ s, atPlace k G v ⁻¹' L v := by
    ext y
    rw [mem, Set.mem_inter_iff, Set.mem_preimage, away, Set.mem_iInter₂]
    constructor
    · intro h
      refine ⟨fun v _ => h v, fun v _ => ?_⟩
      obtain ⟨a, _, ha⟩ := h v
      exact ⟨a, ha⟩
    · rintro ⟨ho, hi⟩ v
      by_cases hv : v ∈ s
      · obtain ⟨a, ha⟩ := hi v hv
        exact ⟨a, trivial, ha⟩
      · exact ho v hv
  rw [hset]
  exact (hz.preimage hp).inter (isClosed_iInter fun v => isClosed_iInter fun hv =>
    (hs v hv).preimage (atPlace k G v).continuous)

end Langlands.TraceFormula
