import Langlands.TraceFormula.Ordinary.OutsideSplitFinite
import Langlands.TraceFormula.Ordinary.OutsideSplitSum

/-! # The rational split torus outside pairing summed over all radii -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily Classical
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting

universe w
variable (D : DiscreteComponent.{w} ℚ (group ℚ)) (f : D.A.D.ordinary.space)
  {V T : Finset (FinitePlace ℚ)} {L M B : Submodule ℝ ℝ}
  (ν : Measure ↥(axis ⊓ Lᗮ))
local notation "P" => (Σ t : ℝ, D.support t)

variable (r : ∀ t : ℝ, D.support t → ↥(axis ⊓ Lᗮ) → ℂ)

/-- A weighted transform on pairs of radius and supported discrete class. -/
def totalTerm (p : P) : ↥(axis ⊓ Lᗮ) → ℂ := orbitPairing D f (r p.1) p.2

/-- Sum over all radius and class pairs of the integrated weighted transform. -/
def totalPairing : ℂ := ∑' p, ∫ x, totalTerm D f r p x ∂ν

private theorem totalTerm_zero {p : P} (hp : p ∉ (finite_rationalVisible D f).toFinset) :
    totalTerm D f r p = 0 := by
  apply orbitPairing_zero
  simpa [rationalVisible] using hp

theorem totalPairing_finite :
    totalPairing D f ν r = ∑ p ∈ (finite_rationalVisible D f).toFinset,
      ∫ x, totalTerm D f r p x ∂ν :=
  tsum_eq_sum fun p hp => by simp [totalTerm_zero D f r hp]

theorem totalPairing_hasSum :
    HasSum (fun t => radiusPairing D f ν (r t)) (totalPairing D f ν r) := by
  have hs : Summable (fun p => ∫ x, totalTerm D f r p x ∂ν) :=
    summable_of_ne_finset_zero (s := (finite_rationalVisible D f).toFinset)
      fun p hp => by simp [totalTerm_zero D f r hp]
  exact hs.hasSum.sigma (fun t => (hs.sigma_factor t).hasSum)

/-- Absolute summability of the integral norms and interchange with the full sum. -/
theorem totalPairing_absolute (hi : ∀ p, Integrable (totalTerm D f r p) ν) :
    Summable (fun p => ∫ x, ‖totalTerm D f r p x‖ ∂ν) ∧
    Integrable (fun x => ∑' p, totalTerm D f r p x) ν ∧
    (∫ x, ∑' p, totalTerm D f r p x ∂ν) = totalPairing D f ν r := by
  let S := (finite_rationalVisible D f).toFinset
  have he (x : ↥(axis ⊓ Lᗮ)) : (∑' p, totalTerm D f r p x) = ∑ p ∈ S, totalTerm D f r p x :=
    tsum_eq_sum fun p hp => congrFun (totalTerm_zero D f r hp) x
  refine ⟨summable_of_ne_finset_zero (s := S) (fun p hp => ?_), ?_, ?_⟩
  · simp [totalTerm_zero D f r hp]
  · simp_rw [he]
    exact integrable_finsetSum S fun p _ => hi p
  · simp_rw [he]
    rw [integral_finsetSum S (fun p _ => hi p), totalPairing_finite]

variable [ν.IsAddHaarMeasure]

theorem totalWeight_integrable (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis)
    (p : P) : Integrable (totalTerm D f (fun t => radiusWeight D t V L) p) ν := by
  have hf := D.A.D.isTest f
  exact (integrable_outsideAt D p.2.property V hL hf.1 hf.2.1 ν).const_mul (D.data.aDisc p.2.val)

theorem totalChange_integrable (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis)
    (p : P) : Integrable (totalTerm D f (fun t => changeWeight D t V T L M B) p) ν := by
  have hf := D.A.D.isTest f
  exact (integrable_changeTerm D p.2.property i hL hm hb hf.1 hf.2.1 ν).const_mul
    (D.data.aDisc p.2.val)

theorem totalWeight_absolute (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis) :
    let w := fun t => radiusWeight D t V L
    Summable (fun p => ∫ x, ‖totalTerm D f w p x‖ ∂ν) ∧
    Integrable (fun x => ∑' p, totalTerm D f w p x) ν ∧
    (∫ x, ∑' p, totalTerm D f w p x ∂ν) = totalPairing D f ν w :=
  totalPairing_absolute D f ν _ (totalWeight_integrable D f ν V hL)

theorem totalChange_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let w := fun t => changeWeight D t V T L M B
    Summable (fun p => ∫ x, ‖totalTerm D f w p x‖ ∂ν) ∧
    Integrable (fun x => ∑' p, totalTerm D f w p x) ν ∧
    (∫ x, ∑' p, totalTerm D f w p x ∂ν) = totalPairing D f ν w :=
  totalPairing_absolute D f ν _ (totalChange_integrable D f ν i hL hm hb)

theorem totalPairing_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    totalPairing D f ν (fun t => radiusWeight D t V L) = ∑ M ∈ leviSpaces (subsystem roots L) axis,
      ∑ B ∈ leviSpaces (subsystem roots L) axis,
        totalPairing D f ν (fun t => changeWeight D t V T L M B) := by
  have hf := D.A.D.isTest f
  let S := leviSpaces (subsystem roots L) axis
  let g := fun (p : P) M B => ∫ x, totalTerm D f (fun t => changeWeight D t V T L M B) p x ∂ν
  have he (p : P) : (∫ x, totalTerm D f (fun t => radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ S, ∑ B ∈ S, g p M B := by
    have eq := congrArg (D.data.aDisc p.2.val * ·)
      (testIntegral_split D p.2.property i hL hf.1 hf.2.1 ν)
    simpa only [g, S, totalTerm, orbitPairing, radiusWeight, changeWeight, orbitCharacter,
      integral_const_mul, testIntegral, Finset.mul_sum] using eq
  simp_rw [totalPairing_finite, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
