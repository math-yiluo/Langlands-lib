import Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof
import Langlands.Analysis.OperatorTraceProof
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Character shifts and the Fourier coefficient of a selected discrete trace -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ENNReal Topology

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedFourier

open SelectedTrace

universe uG uH

variable {G : Type uG} [Group G]

/-- A unitary character on the group and a scalar for the chosen point of the torsor. -/
def shift (χ : G →* Circle) (z : ℂ) (f : G → ℂ) : G → ℂ :=
  fun g => z * (χ g : ℂ) * f g

@[simp] theorem shift_one (f : G → ℂ) : shift 1 1 f = f := by
  funext g
  simp [shift]

theorem shift_mul (χ ψ : G →* Circle) (z w : ℂ) (f : G → ℂ) :
    shift χ z (shift ψ w f) = shift (χ * ψ) (z * w) f := by
  funext g
  simp only [shift, MonoidHom.mul_apply, Circle.coe_mul]
  ring

theorem norm_shift (χ : G →* Circle) (z : ℂ) (f : G → ℂ) (g : G) :
    ‖shift χ z f g‖ = ‖z‖ * ‖f g‖ := by
  simp [shift]

theorem left_shift {χ : G →* Circle} (z : ℂ) {f : G → ℂ} {K : Subgroup G}
    (hχ : ∀ k ∈ K, χ k = 1) (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) :
    ∀ k ∈ K, ∀ y, shift χ z f (k * y) = shift χ z f y := by
  intro k hk y
  simp only [shift, map_mul, hχ k hk, one_mul, hK k hk y]

section Height

variable {A : Type*} [AddCommMonoid A] (b : G →* Multiplicative A)

/-- The imaginary parameter attached to a real additive functional on the height space. -/
def heightCharacter (p : A →+ ℝ) : G →* Circle where
  toFun g := Circle.exp (p (b g).toAdd)
  map_one' := by simp
  map_mul' g h := by simp [Circle.exp_add]

theorem heightCharacter_trivial (p : A →+ ℝ) {K : Subgroup G} (hb : ∀ k ∈ K, b k = 1) :
    ∀ k ∈ K, heightCharacter b p k = 1 := by
  intro k hk
  simp [heightCharacter, hb k hk]

/-- The height on the torsor is the sum of the height at the chosen point and the
group height. The positive sign here pairs with the negative Fourier kernel. -/
theorem shift_height (p : A →+ ℝ) (x : A) (f : G → ℂ) (g : G) :
    shift (heightCharacter b p) (Circle.exp (p x) : ℂ) f g =
      (Circle.exp (p (x + (b g).toAdd)) : ℂ) * f g := by
  simp only [shift, heightCharacter, MonoidHom.coe_mk, OneHom.coe_mk, map_add,
    Circle.exp_add, Circle.coe_mul]

theorem shift_height_add (p q : A →+ ℝ) (x : A) (f : G → ℂ) :
    shift (heightCharacter b p) (Circle.exp (p x) : ℂ)
      (shift (heightCharacter b q) (Circle.exp (q x) : ℂ) f) =
    shift (heightCharacter b (p + q)) (Circle.exp ((p + q) x) : ℂ) f := by
  funext g
  rw [shift_height, shift_height, shift_height, AddMonoidHom.add_apply, Circle.exp_add,
    Circle.coe_mul, mul_assoc]

@[simp] theorem shift_height_zero (x : A) (f : G → ℂ) :
    shift (heightCharacter b 0) (Circle.exp ((0 : A →+ ℝ) x) : ℂ) f = f := by
  funext g
  rw [shift_height]
  simp

end Height

variable [MeasurableSpace G] {μ : Measure G}

theorem integrable_shift {χ : G →* Circle} (z : ℂ) {f : G → ℂ}
    (hχ : AEStronglyMeasurable (fun g => (χ g : ℂ)) μ) (hf : Integrable f μ) :
    Integrable (shift χ z f) μ := by
  exact hf.bdd_mul (c := ‖z‖) (aestronglyMeasurable_const.mul hχ)
    (Eventually.of_forall fun g => by simp)

section Exchange

variable {Λ : Type*} [MeasurableSpace Λ] (η : Measure Λ) {A : Type*} [AddMonoid A]

/-- Fourier integral with kernel `exp (-i⟨λ,X⟩)` for the supplied dual measure. -/
def coefficient (phase : Λ → A →+ ℝ) (t : Λ → ℂ) (x : A) : ℂ :=
  ∫ l, Complex.exp (-(phase l x : ℂ) * Complex.I) * t l ∂η

@[simp] theorem coefficient_zero (phase : Λ → A →+ ℝ) (t : Λ → ℂ) :
    coefficient η phase t 0 = ∫ l, t l ∂η := by
  simp [coefficient]

/-- Integrability of the pointwise sum and exchange with the integral. -/
theorem exchange {J : Type*} [Countable J] (F : J → Λ → ℂ) (t : Λ → ℂ)
    (hs : ∀ l, HasSum (fun j => F j l) (t l)) (hi : ∀ j, Integrable (F j) η)
    (hb : Summable fun j => ∫ l, ‖F j l‖ ∂η) :
    Integrable t η ∧ HasSum (fun j => ∫ l, F j l ∂η) (∫ l, t l ∂η) := by
  have he : (fun l => ∑' j, F j l) = t := funext fun l => (hs l).tsum_eq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (f := fun s : Finset J => fun l => ∑ j ∈ s, F j l)
      atTop (fun s => ?_) (Eventually.of_forall hs)
    exact (integrable_finsetSum s fun j _ => hi j).aestronglyMeasurable
  · change (∫⁻ l, ‖t l‖ₑ ∂η) < ⊤
    calc
      _ ≤ ∫⁻ l, ∑' j, ‖F j l‖ₑ ∂η := lintegral_mono fun l => by
        rw [← (hs l).tsum_eq]
        exact enorm_tsum_le_tsum_enorm
      _ = ∑' j, ∫⁻ l, ‖F j l‖ₑ ∂η :=
        lintegral_tsum fun j => (hi j).aestronglyMeasurable.enorm
      _ = ENNReal.ofReal (∑' j, ∫ l, ‖F j l‖ ∂η) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun _ => norm_nonneg _) hb]
        exact tsum_congr fun j => (ofReal_integral_norm_eq_lintegral_enorm (hi j)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  · have h := hasSum_integral_of_summable_integral_norm hi hb
    rw [he] at h
    exact h

end Exchange

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (μ : Measure G)
  (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)
  (D : Submodule ℂ H) [CompleteSpace D] (U : H ≃ₗᵢ[ℂ] H)

/-- The group character shifts the action, and the base point contributes a scalar. -/
theorem action_shift (χ : G →* Circle) (z : ℂ) (f : G → ℂ)
    (hf : Integrable (shift χ z f) μ) (x : H) :
    action ρ hρ μ hm (shift χ z f) hf (U x) =
      z • ∫ g, f g • (χ g : ℂ) • ρ g (U x) ∂μ := by
  change (∫ g, (z * (χ g : ℂ) * f g) • ρ g (U x) ∂μ) = _
  rw [← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    simp only [mul_smul, smul_comm (χ g : ℂ) (f g)]

/-- Absorb the central scalar `d` in the test with its trace and trace-class effects. -/
theorem normalize (χ : G →* Circle) (z d : ℂ) (f : G → ℂ)
    (hf : Integrable (shift χ z f) μ) (hf' : Integrable (shift χ (d * z) f) μ)
    (ht : IsTraceClass (compressed ρ hρ μ hm D U _ hf)) :
    IsTraceClass (compressed ρ hρ μ hm D U _ hf') ∧
    operatorTrace (compressed ρ hρ μ hm D U _ hf') =
      d * operatorTrace (compressed ρ hρ μ hm D U _ hf) := by
  have h : compressed ρ hρ μ hm D U _ hf' = d • compressed ρ hρ μ hm D U _ hf := by
    apply ContinuousLinearMap.ext
    intro x
    change D.orthogonalProjectionOnto (action ρ hρ μ hm _ hf' (U x)) =
      d • D.orthogonalProjectionOnto (action ρ hρ μ hm _ hf (U x))
    rw [action_shift, action_shift, mul_smul, map_smul]
  rw [h]
  exact ⟨isTraceClass_smul d _ ht, operatorTrace_smul d _ ht⟩

section Family

variable {ρ hρ} (S : Set (isotypicParts ρ hρ)) (K : Subgroup G)
  {Λ : Type*} (χ : Λ → G →* Circle) (z : Λ → ℂ) (f : G → ℂ)
  (hf : Integrable f μ) (hχ : ∀ l, AEStronglyMeasurable (fun g => (χ l g : ℂ)) μ)

local notation "U'" => U.toContinuousLinearEquiv.toContinuousLinearMap

/-- The fixed-vector trace on one selected class after shifting the test. -/
abbrev seriesTerm (E : {E : S // twistImage U E.1.1 = E.1.1}) (l : Λ) : ℂ :=
  fixedTrace ρ hρ E.val.val.val K
    (action ρ hρ μ hm _ (integrable_shift (z l) (hχ l) hf) ∘L U')

/-- The trace on the full selected subspace after shifting the test. -/
abbrev traceAt (l : Λ) : ℂ :=
  operatorTrace (compressed ρ hρ μ hm (space S) U _ (integrable_shift (z l) (hχ l) hf))

/-- The remaining absolute convergence condition involves individual class traces. -/
def AbsoluteConvergence [MeasurableSpace Λ] (η : Measure Λ) : Prop :=
  (∀ E, Integrable (seriesTerm μ hm U S K χ z f hf hχ E) η) ∧
  Summable fun E => ∫ l, ‖seriesTerm μ hm U S K χ z f hf hχ E l‖ ∂η

/-- A summable class weight times a single integrable majorant suffices. -/
theorem absolute_of_bound [MeasurableSpace Λ] (η : Measure Λ)
    (b : {E : S // twistImage U E.1.1 = E.1.1} → ℝ) (r : Λ → ℝ)
    (hb : Summable b) (hr : Integrable r η)
    (hm' : ∀ E, AEStronglyMeasurable (seriesTerm μ hm U S K χ z f hf hχ E) η)
    (hle : ∀ E, ∀ᵐ l ∂η, ‖seriesTerm μ hm U S K χ z f hf hχ E l‖ ≤ b E * r l) :
    AbsoluteConvergence μ hm U S K χ z f hf hχ η := by
  have hi (E) := (hr.const_mul (b E)).mono' (hm' E) (hle E)
  refine ⟨hi, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun E => ?_) (hb.mul_right (∫ l, r l ∂η))⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (hi E).norm (hr.const_mul _) (hle E)

variable [MeasurableMul G] [μ.IsMulLeftInvariant]
  {θ : G ≃* G} {ω : G →* Circle} (hU : TwistCovariant ρ θ ω U)
  (hK : ∀ k ∈ K, ∀ y, f (k * y) = f y) (hc : ∀ l, ∀ k ∈ K, χ l k = 1)
  (he : ∀ l, HasTranslateEstimate ρ μ (space S) (shift (χ l) (z l) f))

include hU hK hc he in
theorem hasSum_shift (l : Λ) :
    HasSum (fun E => seriesTerm μ hm U S K χ z f hf hχ E l)
      (traceAt μ hm U S χ z f hf hχ l) :=
  hasSum_fixed μ hm U S discreteTwistedTrace hU K _ (integrable_shift (z l) (hχ l) hf)
    (left_shift (z l) (hc l) hK) (he l)

include hU hK hc he in
/-- For a class expansion with central factor `d`, the separation uses the test
shifted by the character and scaled by `d` times the base point scalar. -/
theorem separation (d : ℂ) (I R : Λ → ℂ)
    (hI : ∀ l, I l = d * (∑' E, seriesTerm μ hm U S K χ z f hf hχ E l) + R l) :
    DiscreteTermSeparation I R
      (fun l => action ρ hρ μ hm _ (integrable_shift (d * z l) (hχ l) hf)) U S := by
  intro l
  have ht := traceClass ρ hρ μ hm (space S) (invariant S) U _
    (integrable_shift (z l) (hχ l) hf) (he l)
  have hn := normalize ρ hρ μ hm (space S) U (χ l) (z l) d f _
    (integrable_shift (d * z l) (hχ l) hf) ht
  have hs := (hasSum_shift μ hm U S K χ z f hf hχ hU hK hc he l).tsum_eq
  refine ⟨hn.1, (hI l).trans (congrArg (· + R l) ?_)⟩
  exact (congrArg (d * ·) hs).trans hn.2.symm

include hU hK hc he in
/-- The coefficient at the origin integrates over all shifts. Its class expansion
is the unconditional sum of the integrals with the same central factor. -/
theorem fourier_zero [MeasurableSpace Λ] (η : Measure Λ) {A : Type*} [AddMonoid A]
    (phase : Λ → A →+ ℝ) (d : ℂ)
    [Countable {E : S // twistImage U E.1.1 = E.1.1}]
    (ha : AbsoluteConvergence μ hm U S K χ z f hf hχ η) :
    Integrable (fun l => d * traceAt μ hm U S χ z f hf hχ l) η ∧
    HasSum (fun E => d * ∫ l, seriesTerm μ hm U S K χ z f hf hχ E l ∂η)
      (coefficient η phase (fun l => d * traceAt μ hm U S χ z f hf hχ l) 0) := by
  have hx := exchange η (seriesTerm μ hm U S K χ z f hf hχ) (traceAt μ hm U S χ z f hf hχ)
    (hasSum_shift μ hm U S K χ z f hf hχ hU hK hc he) ha.1 ha.2
  rw [coefficient_zero, integral_const_mul]
  exact ⟨hx.1.const_mul d, hx.2.mul_left d⟩

end Family

end Langlands.TraceFormula.TwistedDiscrete.SelectedFourier
