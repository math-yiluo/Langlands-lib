import Langlands.TraceFormula.Ordinary.DiscreteData
import Langlands.Stabilization.Spectral.GLTwoCoefficient

/-! # The measured rational GL₂ family in the ordinary discrete distribution -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.MeasuredGLTwo

open TwistedDiscrete TwistedDiscrete.ProperLevi

local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ GLTwo.G
local notation "idAd" => MulEquiv.refl (AdelicGroupPoints ℚ GLTwo.G)
local notation "w" => GLTwoTransfer.exchange

variable (hF : GLTwoFamilyStatement.{0})

/-- The measured pair of opposite Borels with its common induction data. -/
def borels : GLTwoBorels := Classical.choose hF

local notation "b₀" => borels hF

variable {n : ℕ} (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "B" =>
  ordinaryDatum (InductionData.hG (GLTwoBorels.D (borels hF))) e

private theorem exists_family :
    ∃ R : ProperFamily (b₀).D B Unit,
      (R.levi ()).MF = parabolicLeviRationalImage ℚ (b₀).X.p (b₀).X.l ∧
      (R.levi ()).UP = parabolicUnipotentImage ℚ (b₀).X.p (b₀).X.iU :=
  (Classical.choose_spec hF).2.2.2 B rfl (Or.inl rfl)

/-- The ordinary specialization of the measured family. -/
def parabolics : ProperFamily (b₀).D B Unit := (exists_family hF e).choose

local notation "P₀" => parabolics hF e
local notation "L₀" => ProperFamily.levi (parabolics hF e) ()

theorem diagonal : (L₀).MF = parabolicLeviRationalImage ℚ (b₀).X.p (b₀).X.l :=
  (exists_family hF e).choose_spec.1

theorem upper : (L₀).UP = parabolicUnipotentImage ℚ (b₀).X.p (b₀).X.iU :=
  (exists_family hF e).choose_spec.2

variable (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)

include hA hC in
theorem exchange_calculation :
    (L₀).IsProper ∧ weylOrder Γ (L₀).MF = 2 ∧ (L₀).det 1 = 0 ∧
    ∃ hw : w ∈ twistedNormalizer Γ (L₀).MF idAd,
      let q : TwistedClass Γ (L₀).MF idAd := ⟦⟨w, hw⟩⟧
      (L₀).classDet q = -2 ∧ (∀ r : RegularClass L₀, r.val = q) ∧ (L₀).coefficient q = 1 / 4 := by
  have hn : ∀ d ∈ rationalNormalizer Γ (L₀).MF, d ∈ (L₀).MF ∨ d * (w)⁻¹ ∈ (L₀).MF := by
    rw [diagonal]
    exact (Classical.choose_spec hF).2.2.1
  obtain ⟨hp, ho, -, hd, hex⟩ := hC hA b₀ ((P₀).P ()) (B).θ (P₀).geometric (Or.inl rfl)
    (diagonal hF e) ((P₀).proper ()) hn
  exact ⟨hp, ho, hd, hex⟩

variable (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)

/-- The ordinary discrete data on the measured rational GL₂ family. -/
def data : DiscreteData.{0} ℚ GLTwo.G where
  induction := (b₀).D
  rank := n
  coordinates := e
  frame := frame
  Index := Unit
  parabolics := P₀
  height_proper _ := (exchange_calculation hF e hA hC).1
  height_action l g hg := (hA ((P₀).P l) (B).θ (P₀).geometric |>.2 g hg).1
  weyl_finite _ := Nat.finite_of_card_ne_zero (by
    rw [nat_card_weylGroup, (exchange_calculation hF e hA hC).2.1]
    norm_num)

local notation "D₀" => data hF e hA hC frame
local notation "N" => normOneSubgroup ℚ GLTwo.G

include hA hC in
theorem exchange_mem : w ∈ twistedNormalizer Γ (L₀).MF idAd :=
  (exchange_calculation hF e hA hC).2.2.2.choose

/-- The pair in the ordinary trace sum corresponding to the permutation matrix. -/
def exchangeIndex : (D₀).Pair :=
  ⟨(), ⟨⟦⟨w, exchange_mem hF e hA hC⟩⟧,
    ne_of_eq_of_ne (exchange_calculation hF e hA hC).2.2.2.choose_spec.1 (by norm_num)⟩⟩

local notation "j₀" => exchangeIndex hF e hA hC frame

theorem index_eq (i : (D₀).Pair) : i = j₀ := by
  change (Σ _ : Unit, RegularClass L₀) at i
  obtain ⟨⟨⟩, r⟩ := i
  exact congrArg (Sigma.mk ()) (Subtype.ext
    ((exchange_calculation hF e hA hC).2.2.2.choose_spec.2.1 r))

theorem weight : ((D₀).levi (j₀).1).coefficient (j₀).2.val = 1 / 4 :=
  (exchange_calculation hF e hA hC).2.2.2.choose_spec.2.2

theorem proper_sum (J : (D₀).Pair → ℂ) :
    ∑ i : (D₀).Pair, (((D₀).levi i.1).coefficient i.2.val : ℂ) * J i =
      1 / 4 * J j₀ := by
  let _ : Subsingleton (D₀).Pair :=
    ⟨fun i j => (index_eq hF e hA hC frame i).trans (index_eq hF e hA hC frame j).symm⟩
  rw [Fintype.sum_subsingleton _ j₀, weight]
  norm_num

theorem aDisc (π : UnitaryClass.{0,0} N) :
    (D₀).aDisc π = (mainTerm (b₀).D.hG).coefficient π +
      1 / 4 * ((D₀).terms.properTerm j₀).coefficient π :=
  ((D₀).aDisc_eq π).trans (congrArg ((mainTerm (b₀).D.hG).coefficient π + ·)
    (proper_sum hF e hA hC frame fun i => ((D₀).terms.properTerm i).coefficient π))

theorem trace (t : ℝ) (dg : Measure N) [IsFiniteMeasureOnCompacts dg] (k : C_c(N, ℂ)) :
    (D₀).trace t dg k = (mainTerm (b₀).D.hG).trace ((D₀).atRadius t) dg k +
      1 / 4 * ((D₀).terms.properTerm j₀).trace ((D₀).atRadius t) dg k :=
  ((D₀).trace_eq t dg k).trans
    (congrArg ((mainTerm (b₀).D.hG).trace ((D₀).atRadius t) dg k + ·)
      (proper_sum hF e hA hC frame fun i =>
        ((D₀).terms.properTerm i).trace ((D₀).atRadius t) dg k))

end Langlands.TraceFormula.Ordinary.MeasuredGLTwo
