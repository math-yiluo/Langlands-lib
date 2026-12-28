import Langlands.TraceFormula.Ordinary.OutsideSplitHeight

/-! # Support of the adelic split torus transform and change of places -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily Classical
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

open OutsideSplitting

universe w

variable {K : Type} [Field K] [NumberField K] {V T : Finset (FinitePlace K)}
  {L : Submodule ℝ ℝ}
local notation "A" => AdelicGroupPoints K (group K)

/-- Invariance of the full test by the standard integral level outside `V`. -/
def AtLevel (V : Finset (FinitePlace K)) (f : A → ℂ) : Prop :=
  ∀ k ∈ CanonicalSelectedTrace.outside (G := group K) (levels K).L V, ∀ g, f (k * g) = f g

variable (χ : HeckeCharacter K) {f : AdelicGroupPoints K (group K) → ℂ}

theorem trivial_of_transform (hf : AtLevel V f) {x : ℝ} (hn : testTransform χ f x ≠ 0)
    {k : AdelicGroupPoints K (group K)}
    (hk : k ∈ CanonicalSelectedTrace.outside (G := group K) (levels K).L V) :
    onAdeles χ k = 1 := by
  have he : onAdeles (twist χ x) k * testTransform χ f x = testTransform χ f x := by
    rw [testTransform, ← integral_const_mul]
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun g => f g * onAdeles (twist χ x) g) k)
    apply integral_congr_ae
    filter_upwards with g
    rw [hf k hk, map_mul, mul_left_comm]
  rw [onAdeles_twist, characterLog_eq_zero_on_compactSubgroup K _ _
    (compact_outside (levels K) V) hk, map_zero, inner_zero_left, neg_zero] at he
  apply mul_right_cancel₀ hn
  simpa using he

theorem ramified_of_transform (hf : AtLevel V f) {x : ℝ} (hn : testTransform χ f x ≠ 0) :
    ramified χ ⊆ V := by
  intro v hv
  by_contra h
  rw [ramified, Set.Finite.mem_toFinset] at hv
  apply hv
  intro a ha
  obtain ⟨y, rfl⟩ := (coordinate v).surjective a
  apply Units.ext
  rw [Units.val_one, ← onAdeles_single]
  apply trivial_of_transform χ hf hn
  rw [atOnePlace_eq_ofPlace]
  exact (spectrum K).ofPlace_mem_outside h (k := y) ha

/-- Extend the scalar by zero on orbits ramified outside the exceptional set. -/
def outsideAt (V : Finset (FinitePlace K)) (x : ℝ) : Submodule ℝ ℝ → ℂ :=
  if h : ramified χ ⊆ V then axisOutside (twistedFamily χ h x) else 0

/-- The finite correction for the same extension by zero. -/
def correctionAt (V T : Finset (FinitePlace K)) (x : ℝ) : Submodule ℝ ℝ → ℂ :=
  if h : ramified χ ⊆ V then axisFinite (twistedFamily χ h x) (show Disjoint (T \ V) V from
    Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2) else 0

theorem outsideAt_split (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) (i : V ⊆ T)
    (x : ℝ) : outsideAt χ V x L = OutsideSplitting.convolution (subsystem roots L) axis
      (outsideAt χ T x) (correctionAt χ V T x) := by
  by_cases h : ramified χ ⊆ V
  · rw [outsideAt, outsideAt, correctionAt, dite_eq_left h, dite_eq_left (h.trans i), dite_eq_left h]
    exact axisOutside_split χ h hu hL i x
  · simp [outsideAt, correctionAt, h, OutsideSplitting.convolution]

theorem outsideAt_estimate (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) :
    OutsideEstimate.AnalyticEstimate (fun x : ↥(axis ⊓ Lᗮ) => outsideAt χ V x.val L) := by
  by_cases h : ramified χ ⊆ V
  · simp only [outsideAt, dite_eq_left h]
    exact axisOutside_estimate χ h hu hL
  · simp only [outsideAt, dite_eq_right h, Pi.zero_apply]
    exact OutsideEstimate.AnalyticEstimate.zero

variable (D : DiscreteComponent.{w} K (group K)) {t : ℝ}
  {π : UnitaryClass.{0,0} (normOneSubgroup K (group K))} (hp : π ∈ D.support t)

local notation "ψ" => discreteCharacter π (occurs_main D hp)

include hp in
theorem selected_iff (q : (spectrum K).Family V) :
    SelectedParameter D π q ↔ ∃ h : ramified ψ ⊆ V, q = family ψ V h := by
  constructor
  · rintro ⟨ν, c, hl, hr⟩
    exact ⟨discreteCharacter_ramified π (occurs_main D hp) hl,
      (discreteFamily_iff π (occurs_main D hp) hl q).mp hr⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨ν, hν, -⟩ := hp.1.1
    obtain ⟨y, hy, hy0, -⟩ := hν.2.1
    have hfixed : π.OutsideFixed (reductive K) (levels K) V := by
      refine ⟨y, hy, hy0, fun k hk => ?_⟩
      rw [← (levels K).away_eq] at hk
      obtain ⟨b, hb, rfl⟩ := hk
      exact (discreteCharacter_action π (occurs_main D hp) b.val ⟨y, hy⟩).trans (by
        rw [onAdeles_level ψ h b hb, one_smul])
    obtain ⟨c, hc⟩ := π.exists_heckeLabel (reductive K) (levels K) V ν hν hfixed
      (OutsideAlgebra.commutative _ _ (sphericalOff K V))
    exact ⟨ν, c, hc, (discreteFamily_iff π (occurs_main D hp) hc _).mpr rfl⟩

include hp in
theorem selected_of_transform (hf : AtLevel V f) {x : ℝ} (hn : testTransform ψ f x ≠ 0) :
    ∃! q : (spectrum K).Family V, SelectedParameter D π q := by
  have h := ramified_of_transform ψ hf hn
  refine ⟨family ψ V h, (selected_iff D hp _).mpr ⟨h, rfl⟩, fun q hq => ?_⟩
  obtain ⟨_, he⟩ := (selected_iff D hp q).mp hq
  exact he

include hp in
theorem outsideAt_of_selected {q : (spectrum K).Family V} (hq : SelectedParameter D π q)
    (x : ℝ) : outsideAt ψ V x = axisOutside (axisTranslate q x) := by
  obtain ⟨ν, c, hl, hr⟩ := hq
  rw [(discreteFamily_iff π (occurs_main D hp) hl q).mp hr, axisTranslate_discrete,
    outsideAt, dite_eq_left (discreteCharacter_ramified π (occurs_main D hp) hl)]

include hp in
theorem integrable_outsideAt (V : Finset (FinitePlace K)) (hL : L ∈ leviSpaces roots axis)
    (hf : IsAdelicSmoothFunction K (group K) f) (hk : HasCompactSupport f)
    (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] :
    Integrable (fun x : ↥(axis ⊓ Lᗮ) => outsideAt ψ V x.val L * testTransform ψ f x.val) ν := by
  simp_rw [testTransform_eq]
  exact integrable_heightPairing (heightChart K) (reductive K) D.data.induction.hsmooth
    (outsideAt_estimate ψ (discreteCharacter_unitary π (occurs_main D hp)) hL) ν hf hk
    (bounded_discreteCharacter π (occurs_main D hp)) (fun x => frequency x.val)
    (by unfold frequency; fun_prop) (by positivity : 0 ≤ 2 * Real.pi) (fun x => frequency_bound x.val)

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
