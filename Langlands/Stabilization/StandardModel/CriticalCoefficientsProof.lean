import Langlands.Stabilization.StandardModel.CriticalCoefficients
import Langlands.Stabilization.StandardModel.WeylWeightsProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Evaluation of the twisted coefficients -/

open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Parameter
open Endoscopy.Tempered.MokComponents

universe u v

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F]
  [NumberField F] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a}

omit [TopologicalSpace W] in
private theorem twistedKappa (h : Global.KappaOrdersStatement.{u})
    (hL : ClassicalGLTwist L) : componentOrder (kappaG L) = 2 := by
  obtain ⟨N, hN, ⟨e, hc, hl, ht⟩ | ⟨H, hH, e, hc, hl, ht⟩⟩ := hL
  · exact (h.1 L N hN e hc hl ht).2
  · exact (h.2.1 L N hN H hH e hc hl ht).2

private theorem cyclicRatio (h : KerOneStatement) (A : GlobalData F D)
    (hA : SimpleTwist A) : k A = 1 := by
  have hG := (h A.G.ρ A.G.smooth).2 hA.cyclicG
  have hH := (h A.H.ρ A.H.smooth).2 hA.cyclicH
  have g : A.G.kernelOrder = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hG, inferInstance⟩
  have e : A.H.kernelOrder = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hH, inferInstance⟩
  simp [k, g, e]

private theorem orbitCancellation {O : Type*} [Group O] [Finite O]
    (H : Subgroup O) (S : Type*) :
    1 / (2 * Nat.card O : ℚ) * classicalConstant H S =
      1 / (2 * Nat.card H * Nat.card S) := by
  have hi : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  rw [classicalConstant, ← H.card_mul_index, Nat.cast_mul]
  simp only [one_div, mul_inv_rev, mul_assoc]
  field_simp

private theorem companionOrder : Nat.card (Case2 1) = 1 := by
  have : IsEmpty {i : Fin 1 // (i : ℕ) ≠ 0} :=
    ⟨fun i => i.property (by omega)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

theorem criticalCoefficients : CriticalCoefficientsStatement.{u,v} := by
  intro ker kap W _ _ F _ _ L a D A hA
  have : Finite D.Out := hA.outer
  have hk := twistedKappa kap hA.ambient
  have hb : barredCentreOrder D = 1 := Subgroup.relIndex_eq_one.mpr hA.centre
  have hc := cyclicRatio ker A hA
  have hι : arthurCoefficient A = 1 / (2 * Nat.card D.Out) := by
    simp [arthurCoefficient, hk, hb, hc, mul_comm]
  refine ⟨⟨hk, hb, hc, hι⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro H S
    rw [hι, orbitCancellation]
  · intro H S _ _ q x hx
    rw [hι, orbitCancellation, torusWeight_eq, ite_eq_left hx]
    have hH : 0 < Nat.card H := Nat.card_pos
    have hS : 0 < Nat.card S := Nat.card_pos
    positivity
  · rw [hι, orbitCancellation, torusWeight_eq, ite_eq_left (by intro; rfl), card_case1 (le_refl 1)]
    norm_num [tIndex]
  · intro n hn
    rw [hι, orbitCancellation, companionOrder, weylWeights.1 n hn]
    norm_num
  · intro ht
    have hi : arthurCoefficient A = 1 / 2 := by simp [hι]
    refine ⟨hi, ?_⟩
    intro q r h x
    rw [hi, unitaryWeight_eq, pow_succ]
    split <;> simp

end Langlands.Stabilization.StandardModel
