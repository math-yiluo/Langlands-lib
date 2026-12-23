import Langlands.TraceFormula.Ordinary.IntertwiningTrace

/-! # Estimates for the split traces by differentiation of the test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe u v w

namespace WeightedOperators

variable {V : Type u} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{v} V)

theorem norm_pairing_mul_le (f g : V) (A : T.space →L[ℂ] T.space) (z : ℂ) {c : ℝ}
    (he : T.action g = z • T.action f) (hc : HasTracePairingBound (T.action g) c) :
    ‖T.pairing f A‖ * ‖z‖ ≤ ‖A‖ * c := by
  have he' : T.pairing g A = z • T.pairing f A := by
    change operatorTrace (A ∘L T.action g) = _
    rw [he, ContinuousLinearMap.comp_smul]
    exact operatorTrace_smul _ _ (isTraceClass_postcomp _ _ (T.traceClass f))
  simpa only [he', norm_smul, mul_comm ‖z‖] using T.norm_pairing_le g A hc

end WeightedOperators

namespace LeviInputs.Level.IntertwiningData

open LeviSystem

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {M K N : S.Levi} {h : M ≤ N}
  (A : IntertwiningData.{v,w} C h) (D : OutsideData C) (f : L.Tests N)
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- Bounds on a sequence of differentiated tests and on the normalized
weight. The scalar by which the action changes can depend on the class. -/
structure DerivativeBounds where
  symbol : L.RelativeTwists h → ℂ
  lower : ∀ η, 1 + ‖D.parameter h η‖ ≤ ‖symbol η‖
  test : ℕ → L.Tests N
  derivative : ∀ n η, (A.induced σ.val η).action (test n) =
    (symbol η)^n • (A.induced σ.val η).action f
  bound : ℕ → ℝ
  uniform : ∀ n η, HasTracePairingBound ((A.induced σ.val η).action (test n)) (bound n)
  degree : ℕ
  scale : ℝ
  growth : ∀ η, ‖A.localWeight i k σ η‖ ≤ scale * (1 + ‖D.parameter h η‖)^degree
  measurable : StronglyMeasurable (A.localTrace f i k σ)

namespace DerivativeBounds

variable {A D f i k σ} (E : A.DerivativeBounds D f i k σ)

def constant (n : ℕ) : ℝ := E.scale * E.bound (n + E.degree)

theorem decay (n : ℕ) (η : L.RelativeTwists h) :
    ‖A.localTrace f i k σ η‖ * (1 + ‖D.parameter h η‖)^n ≤ E.constant n := by
  have hb := E.uniform (n + E.degree) η
  apply le_of_mul_le_mul_right _ (show 0 < (1 + ‖D.parameter h η‖)^E.degree by positivity)
  rw [mul_assoc, ← pow_add]
  calc
    _ ≤ ‖A.localTrace f i k σ η‖ * ‖(E.symbol η)^(n + E.degree)‖ := by
      rw [norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (E.lower η) _) (norm_nonneg _)
    _ ≤ ‖A.localWeight i k σ η‖ * E.bound (n + E.degree) :=
      (A.induced σ.val η).norm_pairing_mul_le f _ _ _ (E.derivative _ η) hb
    _ ≤ E.scale * (1 + ‖D.parameter h η‖)^E.degree * E.bound (n + E.degree) :=
      mul_le_mul_of_nonneg_right (E.growth η) hb.2.1
    _ = _ := by rw [constant, mul_right_comm]

include E in
theorem integrable (H : D.HeightPairing) :
    Integrable (D.fullTerm i k σ (A.localTrace f i k σ)) (P.axis h) :=
  OutsideData.integrable_fullTerm H i k σ _ E.measurable fun n => ⟨_, E.decay n⟩

end DerivativeBounds

/-- Weighted absolute value of the outside ratio, without the discrete coefficient. -/
def momentDensity (n : ℕ) (η : L.RelativeTwists (i.trans k)) : ℝ :=
  ‖D.ratio M K σ (D.parameter i (L.restrictTwist i k η))‖ / (1 + ‖D.parameter (i.trans k) η‖)^n

theorem exists_moment (H : D.HeightPairing) :
    ∃ n : ℕ, Integrable (momentDensity D i k σ n) (P.axis (i.trans k)) := by
  have := D.haar (i.trans k)
  have hr := RelativeAxes.estimate_project (D.antitone_a i) (D.antitone_a k) (D.estimate i σ)
  obtain ⟨n, hn⟩ := hr.weighted ((P.axis (i.trans k)).map (D.parameter (i.trans k)))
  refine ⟨n, ?_⟩
  unfold momentDensity
  simpa only [OutsideData.parameter_restrict H, Function.comp_def] using
    (hn n le_rfl).comp_measurable (D.parameter (i.trans k)).measurable

namespace DerivativeBounds

variable {A D f i k σ} (E : A.DerivativeBounds D f i k σ)

/-- A majorant involving one weighted moment of the outside ratio. -/
def cost (H : D.HeightPairing) : ℝ :=
  let n := (exists_moment D i k σ H).choose
  ‖(C.component M).data.aDisc σ.val.val‖ * E.constant n *
    ∫ η, momentDensity D i k σ n η ∂P.axis h

theorem norm_le (n : ℕ) (η : L.RelativeTwists h) :
    ‖D.fullTerm i k σ (A.localTrace f i k σ) η‖ ≤
      ‖(C.component M).data.aDisc σ.val.val‖ * E.constant n * momentDensity D i k σ n η := by
  rw [OutsideData.fullTerm, OutsideData.term, norm_mul, norm_mul, momentDensity, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_assoc, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_comm (E.constant n)]
  exact mul_le_mul_of_nonneg_left (E.decay n η) (norm_nonneg _)

theorem integral_norm_le (H : D.HeightPairing) :
    (∫ η, ‖D.fullTerm i k σ (A.localTrace f i k σ) η‖ ∂P.axis h) ≤ E.cost H := by
  unfold cost
  dsimp only
  rw [← integral_const_mul]
  exact integral_mono (E.integrable H).norm
    ((exists_moment D i k σ H).choose_spec.const_mul _) (E.norm_le _)

theorem integral_norm_branch_le (H : D.HeightPairing) (hn : D.NormalizedAxes)
    (W : L.CharacterData.{0,v})
    (hc : ∀ᵐ ξ ∂P.axis i, (∫ ψ, A.localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
      W.weighted N K k (P.branch i (C.inside M σ) ξ) f) :
    (∫ ξ, ‖D.term i σ ξ * W.weighted N K k (P.branch i (C.inside M σ) ξ) f‖ ∂P.axis i) ≤
      E.cost H := by
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    ((OutsideData.integral_norm_fibre_le H i k σ _ hn (E.integrable H)).trans
      (E.integral_norm_le H))
  filter_upwards [hc] with ξ hξ
  rw [hξ]

end DerivativeBounds
variable (H : D.HeightPairing) (hn : D.NormalizedAxes) (W : L.CharacterData.{0,v})
  (E : ∀ σ : C.Spherical M, A.DerivativeBounds D f i k σ)
  (hc : ∀ σ : C.Spherical M, ∀ᵐ ξ ∂P.axis i,
    (∫ ψ, A.localTrace f i k σ (D.join i k (ξ, ψ)) ∂P.axis k) =
      W.weighted N K k (P.branch i (C.inside M σ) ξ) f)

include hn hc in
theorem summable_orbit (hs : Summable (fun σ => (E σ).cost H)) :
    Summable (fun p => ∫ ξ, ‖D.orbitTerm i (fun π => W.weighted N K k π f) p ξ‖ ∂P.axis i) := by
  apply ((C.orbitEquiv M).summable_iff.mpr hs).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro p
  have hb := (E (C.orbitEquiv M p)).integral_norm_branch_le H hn W (hc (C.orbitEquiv M p))
  rw [GlobalLabels.inside_orbitEquiv] at hb
  exact hb

include hc in
theorem summable_orbit_of_finite
    (hf : {σ : C.Spherical M | ∃ η, (A.induced σ.val η).action f ≠ 0}.Finite) :
    Summable (fun p => ∫ ξ, ‖D.orbitTerm i (fun π => W.weighted N K k π f) p ξ‖ ∂P.axis i) := by
  apply summable_of_ne_finset_zero (s := (hf.preimage (C.orbitEquiv M).injective.injOn).toFinset)
  intro p hp
  have hz : ∀ η, (A.induced (C.orbitEquiv M p).val η).action f = 0 := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_exists,
      not_not] using hp
  apply integral_eq_zero_of_ae
  filter_upwards [hc (C.orbitEquiv M p)] with ξ hξ
  have hz' : ∀ η, A.localTrace f i k (C.orbitEquiv M p) η = 0 := by
    intro η
    change operatorTrace (_ ∘L (A.induced (C.orbitEquiv M p).val η).action f) = 0
    rw [hz, ContinuousLinearMap.comp_zero, operatorTrace_zero]
  simp only [hz', integral_zero, GlobalLabels.inside_orbitEquiv] at hξ
  simp only [OutsideData.orbitTerm, ← hξ, mul_zero, norm_zero, Pi.zero_apply]

end LeviInputs.Level.IntertwiningData
end Langlands.TraceFormula.Ordinary
