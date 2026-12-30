import Langlands.TraceFormula.Ordinary.OutsideSplitPrincipal

/-! # Outside sums of actual normalized principal series traces over `ℚ` -/

noncomputable section

open MeasureTheory Langlands.GMFamily Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open InducingKernel OutsideSplitting

universe w

variable (A : TestCompacts ℚ (ambientGroup ℚ)) (hA : IsMaximalCompact A.K)
  (a : A.ordinary.space) (D : DiscreteComponent.{w} ℚ (group ℚ))
  {L : Submodule ℝ ℝ} (ν : Measure ↥(axis ⊓ Lᗮ))
  (r : ∀ t : ℝ, D.support t → ↥(axis ⊓ Lᗮ) → ℂ)

local notation "P" => (Σ t : ℝ, D.support t)

/-- The constant term as an ordinary test on the torus. -/
def ordinaryDescent : D.A.D.ordinary.space :=
  ⟨_, rational_ordinary D.A.D (torusTest ℚ A hA a) (smooth_torusTest ℚ A hA a)⟩

theorem unitary_orbit {t : ℝ} (π : D.support t) : (orbitCharacter D π).IsUnitary :=
  discreteCharacter_unitary π.val (occurs_main D π.property)

/-- A weighted trace on the normalized principal series for a radius and discrete class. -/
def principalTerm (p : P) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  D.data.aDisc p.2.val * (r p.1 p.2 x *
    operatorTrace (principalOp ℚ A hA (orbitCharacter D p.2) x.val (unitary_orbit D p.2) a))

theorem principalTerm_eq :
    principalTerm A hA a D r = totalTerm D (ordinaryDescent A hA a D) r := by
  funext p x
  unfold principalTerm
  rw [principalOp_character ℚ A hA (orbitCharacter D p.2) x.val (unitary_orbit D p.2) a]
  rw [← show ⇑(torusTest ℚ A hA a) = (testChart ℚ A hA).ordinaryChart.constantTerm
    Measure.haar Measure.haar 1 (adelicTest A a) from funext (torusTest_eq ℚ A hA a)]
  rfl

theorem principalTerm_hasSum :
    HasSum (fun t => ∑' π : D.support t,
      ∫ x, principalTerm A hA a D r ⟨t, π⟩ x ∂ν)
      (∑' p, ∫ x, principalTerm A hA a D r p x ∂ν) := by
  rw [principalTerm_eq]
  exact totalPairing_hasSum D (ordinaryDescent A hA a D) ν r

variable [ν.IsAddHaarMeasure] {V T : Finset (FinitePlace ℚ)}

theorem principalTerm_absolute (V : Finset (FinitePlace ℚ)) (hL : L ∈ leviSpaces roots axis) :
    let z := principalTerm A hA a D (fun t => radiusWeight D t V L)
    (∀ p, Integrable (z p) ν) ∧ Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = ∑' p, ∫ x, z p x ∂ν := by
  rw [principalTerm_eq]
  exact ⟨totalWeight_integrable D _ ν V hL, totalWeight_absolute D _ ν V hL⟩

theorem principalChange_absolute (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    {M B : Submodule ℝ ℝ} (hm : M ∈ leviSpaces (subsystem roots L) axis)
    (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    let z := principalTerm A hA a D (fun t => changeWeight D t V T L M B)
    (∀ p, Integrable (z p) ν) ∧ Summable (fun p => ∫ x, ‖z p x‖ ∂ν) ∧
      Integrable (fun x => ∑' p, z p x) ν ∧
      (∫ x, ∑' p, z p x ∂ν) = ∑' p, ∫ x, z p x ∂ν := by
  rw [principalTerm_eq]
  exact ⟨totalChange_integrable D _ ν i hL hm hb, totalChange_absolute D _ ν i hL hm hb⟩

theorem principalTerm_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis) :
    (∑' p, ∫ x, principalTerm A hA a D (fun t => radiusWeight D t V L) p x ∂ν) =
      ∑ M ∈ leviSpaces (subsystem roots L) axis, ∑ B ∈ leviSpaces (subsystem roots L) axis,
        ∑' p, ∫ x, principalTerm A hA a D (fun t => changeWeight D t V T L M B) p x ∂ν := by
  simp only [principalTerm_eq]
  exact totalPairing_split D (ordinaryDescent A hA a D) ν i hL

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
