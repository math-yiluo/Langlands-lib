import Langlands.TraceFormula.Ordinary.ParabolicCorrection
import Langlands.TraceFormula.Ordinary.CorrectedRay
import Langlands.TraceFormula.Ordinary.MatrixRay

/-! # Relative half shifts for the canonical chamber normalization -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Langlands.GMFamily Filter
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting.ShiftRatios

open OutsideSplitting OutsideRatios WeightedCharacter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R P : Finset E} {a : Submodule ℝ E}
  (s : ShiftRatios P)

def relative (a : Submodule ℝ E) : Family a :=
  rootProduct a P (fun _ _ => 1) fun α v => s.neg α (v / 2) / s.pos α (v / 2)

/-- The correction acts at the opposite root with the coordinate reversed. -/
def jet (hR : IsRootSet R) (hP : P ∈ parabolics R a) : RootJet R :=
  RootJet.half (s := P.image Neg.neg) (by
    intro β hβ
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    exact hR.neg_mem (chamber_root hP hα).1)
    (fun β v => s.neg (-β) (-v)) (by
      intro β hβ
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
      obtain ⟨_, _, hn, hn₀⟩ := s.regular α hα
      simp only [neg_neg, neg_zero, hn₀, ne_eq, one_ne_zero, not_false_eq_true, true_and]
      have hi : AnalyticAt ℝ (fun v : ℝ => -v) 0 := analyticAt_id.neg
      exact (hn.comp_of_eq hi (by simp)).differentiableAt)

theorem jet_fixed (hR : IsRootSet R) (hP : P ∈ parabolics R a) :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a,
      (s.jet hR hP).act (s.fixed a) Q Λ = s.relative a Q Λ := by
  have hv : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ α ∈ P,
      s.neg α (Λ (restrictedRoot a α)) ≠ 0 ∧
      s.neg α (Λ (restrictedRoot a α) / 2) ≠ 0 := by
    refine (eventually_all_finset _).mpr fun α hα => ?_
    obtain ⟨_, _, hn, hn₀⟩ := s.regular α hα
    have ht : ContinuousAt (fun Λ : StrongDual ℝ a => Λ (restrictedRoot a α)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)).continuous.continuousAt
    exact ((hn.continuousAt.comp_of_eq ht (by simp)).eventually_ne (by simp [hn₀])).and
      ((hn.continuousAt.comp_of_eq (ht.div_const 2) (by simp)).eventually_ne (by simp [hn₀]))
  filter_upwards [hv] with Λ hΛ Q hQ
  simp only [jet, RootJet.half, RootJet.act, correct, fixed, relative, rootProduct]
  rw [Finset.prod_image neg_injective.injOn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α hα => ?_
  obtain ⟨hr, hne⟩ := chamber_root hP hα
  have hn := Chamber.neg_mem_iff hR hQ hr hne
  by_cases hm : α ∈ Q
  · simp [hn, hm]
  obtain ⟨h₁, h₂⟩ := hΛ α hα
  have h₀ := (s.regular α hα).2.2.2
  have he : restrictedRoot a (-α) = -restrictedRoot a α := map_neg _ _
  simp only [hn, hm, he, map_neg, not_false_eq_true, ↓reduceIte, halfCorrection, neg_neg,
    neg_zero, h₀, inv_one, one_mul, density, div_eq_mul_inv, mul_inv_rev]
  field_simp

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {p : X → Y} {U : Submodule ℝ E} (r : ChamberRay R U)

/-- The quotient at the shifted point divided by its value at the base point.
It suffices to control the quotient itself, with unit modulus at the base. -/
theorem relative_control (S : X → ShiftRatios P)
    (h : ∀ α ∈ P, ∃ f : X → ℝ → ℂ, Nonempty (RayControl p f) ∧
      (∀ x, ‖f x 0‖ = 1) ∧ ∀ x, (fun t => (f x 0)⁻¹ * f x t) =ᶠ[𝓝 0]
        fun t : ℝ => let v := extendParam U a (t • r.dir) (restrictedRoot a α)
                     (S x).neg α (v / 2) / (S x).pos α (v / 2))
    (Q : Finset E) :
    Nonempty (RayControl p (fun x t => (S x).relative a Q (extendParam U a (t • r.dir)))) := by
  unfold relative rootProduct
  refine RayControl.prod P (fun α x t =>
    (if α ∈ Q then fun _ => (1 : ℂ) else fun v => (S x).neg α (v / 2) / (S x).pos α (v / 2))
      (extendParam U a (t • r.dir) (restrictedRoot a α))) ?_
  intro α hα
  by_cases hQ : α ∈ Q
  · simp only [ite_eq_left hQ]
    exact ⟨RayControl.const p 1⟩
  simp only [ite_eq_right hQ]
  obtain ⟨f, ⟨hf⟩, hn, he⟩ := h α hα
  have h₀ : ∀ x, f x 0 ≠ 0 := fun x => norm_pos_iff.mp (by rw [hn]; exact one_pos)
  have hb : PolynomialBound p (fun x => (f x 0)⁻¹) := ⟨0, 1, by simp [hn]⟩
  let D := (hf.inv h₀ hb).freeze.mul hf
  exact ⟨{ D with germ := fun x => (he x).symm.trans (D.germ x)
                  agrees := fun x => (D.agrees x).trans (he x) }⟩

end Langlands.TraceFormula.Ordinary.ChamberSplitting.ShiftRatios
