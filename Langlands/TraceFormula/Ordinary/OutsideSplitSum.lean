import Langlands.TraceFormula.Ordinary.OutsideSplitRadius
import Langlands.TraceFormula.Ordinary.MinimalLevi

/-! # Absolute convergence and change of places on the fixed-radius split torus spectrum -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily Classical
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.CompactIwasawa
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting

universe w
variable {K : Type} [Field K] [NumberField K] (D : DiscreteComponent.{w} K (group K))
  {V T : Finset (FinitePlace K)} {t : ℝ} {L M B : Submodule ℝ ℝ}
  (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)

include hC hK in
theorem main_profiles (t : ℝ) : (mainTerm (reductive K)).FiniteProfiles (reductive K)
    (D.data.atRadius t) D.A.D := by
  have h := D.finiteProfiles_of_noProperParabolic hC hK
    (noProperParabolic_of_torus (reductive K) (isSplitTorus_splitTorus Unit).isTorus) t
  exact h none

/-- Outside coefficient as a function on the supported classes and the quotient axis. -/
def radiusWeight (t : ℝ) (V : Finset (FinitePlace K)) (L : Submodule ℝ ℝ)
    (π : D.support t) (x : ↥(axis ⊓ Lᗮ)) : ℂ := outsideAt (orbitCharacter D π) V x.val L

/-- One pair of Levi spaces in the change of the outside place set. -/
def changeWeight (t : ℝ) (V T : Finset (FinitePlace K)) (L M B : Submodule ℝ ℝ)
    (π : D.support t) : ↥(axis ⊓ Lᗮ) → ℂ := changeTerm (orbitCharacter D π) V T L M B

variable (f : D.A.D.ordinary.space) (ν : Measure ↥(axis ⊓ Lᗮ))

/-- Pair an orbit weight with the discrete coefficient and the full Hecke test transform. -/
def radiusPairing (r : D.support t → ↥(axis ⊓ Lᗮ) → ℂ) : ℂ :=
  ∑' π, ∫ x, orbitPairing D f r π x ∂ν

include hC hK in
theorem radiusPairing_finite (r : D.support t → ↥(axis ⊓ Lᗮ) → ℂ) :
    radiusPairing D f ν r = ∑ π ∈ (finite_visibleOrbits D (main_profiles D hC hK t) f).toFinset,
      ∫ x, orbitPairing D f r π x ∂ν := by
  apply tsum_eq_sum
  intro π hp
  have hz := orbitPairing_zero D f r (π := π) (by simpa using hp)
  simp [hz]

variable [ν.IsAddHaarMeasure]

include hC hK in
theorem radiusWeight_absolute (t : ℝ) (V : Finset (FinitePlace K)) (hL : L ∈ leviSpaces roots axis) :
    Summable (fun π => ∫ x, ‖orbitPairing D f (radiusWeight D t V L) π x‖ ∂ν) ∧
    Integrable (fun x => ∑' π, orbitPairing D f (radiusWeight D t V L) π x) ν ∧
    (∫ x, ∑' π, orbitPairing D f (radiusWeight D t V L) π x ∂ν) =
      radiusPairing D f ν (radiusWeight D t V L) := by
  have hf := D.A.D.isTest f
  exact sum_integral_orbitPairing D f ν (main_profiles D hC hK t) _ fun π =>
    (integrable_outsideAt D π.property V hL hf.1 hf.2.1 ν).const_mul (D.data.aDisc π.val)

include hC hK in
theorem changeWeight_absolute (t : ℝ) (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    Summable (fun π => ∫ x, ‖orbitPairing D f (changeWeight D t V T L M B) π x‖ ∂ν) ∧
    Integrable (fun x => ∑' π, orbitPairing D f (changeWeight D t V T L M B) π x) ν ∧
    (∫ x, ∑' π, orbitPairing D f (changeWeight D t V T L M B) π x ∂ν) =
      radiusPairing D f ν (changeWeight D t V T L M B) := by
  have hf := D.A.D.isTest f
  exact sum_integral_orbitPairing D f ν (main_profiles D hC hK t) _ fun π =>
    (integrable_changeTerm D π.property i hL hm hb hf.1 hf.2.1 ν).const_mul (D.data.aDisc π.val)

include hC hK in
theorem radiusPairing_split (t : ℝ) (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    radiusPairing D f ν (radiusWeight D t V L) = ∑ M ∈ leviSpaces (subsystem roots L) axis,
      ∑ B ∈ leviSpaces (subsystem roots L) axis, radiusPairing D f ν (changeWeight D t V T L M B) := by
  have hf := D.A.D.isTest f
  let S := leviSpaces (subsystem roots L) axis
  let g := fun (π : D.support t) M B => ∫ x, orbitPairing D f (changeWeight D t V T L M B) π x ∂ν
  have he (π : D.support t) : (∫ x, orbitPairing D f (radiusWeight D t V L) π x ∂ν) =
      ∑ M ∈ S, ∑ B ∈ S, g π M B := by
    have eq := congrArg (D.data.aDisc π.val * ·)
      (testIntegral_split D π.property i hL hf.1 hf.2.1 ν)
    simpa only [g, S, orbitPairing, radiusWeight, changeWeight, orbitCharacter, integral_const_mul,
      testIntegral, Finset.mul_sum] using eq
  simp_rw [radiusPairing_finite D hC hK f ν, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
