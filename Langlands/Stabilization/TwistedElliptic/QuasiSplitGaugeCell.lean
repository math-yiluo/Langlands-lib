import Langlands.Global.AdelicHorosphereMean
import Langlands.Global.WeightedIdealCount
import Langlands.Stabilization.TwistedElliptic.TamagawaTraceReductionProof
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # An open cell criterion for absolute quasi-split volume -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology NumberField
open scoped CategoryTheory.MonObj nonZeroDivisors Classical

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity

universe u

/-- An ideal expansion for a sequence of counts and the matching additive mass.
The same coefficients occur in both formulas. -/
def HasIdealExpansion (z : ℕ → ℝ) (M : ℝ) : Prop :=
  ∃ (k : ℕ) (E : Fin k → Type u) (_ : ∀ i, Field (E i)) (_ : ∀ i, NumberField (E i))
    (r : Fin k → ℝ) (w : Fin k → ℕ) (α : Type u)
    (I : α → ∀ i, (FractionalIdeal (𝓞 (E i))⁰ (E i))ˣ) (c : α → ℝ),
    (∀ i, r i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ i, 0 < w i) ∧
    Summable (fun a => c a * ∏ i, IdealCount.mass (I a i)) ∧
    (∀ n : ℕ, z n = ∑' a, c a * ∏ i, IdealCount.count (I a i) (r i) (Real.exp (w i) ^ n)) ∧
    M = (∏ i, r i ^ Module.finrank ℚ (E i) / unitBallCovolume (E i)) *
      ∑' a, c a * ∏ i, IdealCount.mass (I a i)

/-- Existence of a positive compact continuity test whose translated unipotent counts
and gauge mass admit a common expansion in fractional ideals. -/
def QuasiSplitGaugeCellStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel G d), IsSimplyConnected G → IsQuasiSplit G →
    a.ProductNormalized →
    ∃ (P U : GroupScheme (Spec (CommRingCat.of F)))
      (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (j : P ⟶ G) (i : U ⟶ G)
      (du : Measure (AdelicGroupPoints F U)) (S : Set (AdelicGroupPoints F U))
      (ν : Measure (AdelicGroupPoints F G)) (K : Set (AdelicGroupPoints F G)),
      (Dynamic.parabolic χ).IsRepresentedBy j ∧ IsGeometricBorelSubgroup j ∧
      (Dynamic.unipotent χ).IsRepresentedBy i ∧ du.IsHaarMeasure ∧
      IsFundamentalDomain (rationalSubgroup F U) S du ∧ du S = 1 ∧ IsCompact (closure S) ∧
      IsProbabilityMeasure ν ∧ (∃ C, IsCompact C ∧ ν Cᶜ = 0) ∧
      IsCompact K ∧ a.m.map Subtype.val (frontier K) = 0 ∧
      0 < (a.m.map Subtype.val K).toReal ∧
      HasIdealExpansion.{u} (horosphereCount χ i du S ν K) (a.m.map Subtype.val K).toReal

open NumberField.mixedEmbedding NumberField.InfinitePlace Metric in
/-- Conversion from ordinary Lebesgue volume and complex area to closed unit ball scale. -/
theorem idealCount_density (E : Type u) [Field E] [NumberField E] {r : ℝ} (hr : 0 < r) :
    IdealCount.density E r = r ^ Module.finrank ℚ E / unitBallCovolume E := by
  have hvol : volume.real (closedBall (0 : mixedSpace E) 1) =
      2 ^ nrRealPlaces E * Real.pi ^ nrComplexPlaces E := by
    rw [measureReal_def, show (0 : mixedSpace E) = (0, 0) from rfl,
      ← closedBall_prod_same, closedBall_pi _ zero_le_one, closedBall_pi _ zero_le_one,
      Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
    simp only [Real.volume_closedBall, Complex.volume_closedBall, mul_one, ENNReal.ofReal_one,
      one_pow, one_mul, Finset.prod_const, Finset.card_univ, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two, ENNReal.coe_toReal,
      NNReal.coe_real_pi, nrRealPlaces, nrComplexPlaces]
  rw [IdealCount.density, Measure.addHaar_real_closedBall' volume _ hr.le, hvol,
    mixedEmbedding.finrank, unitBallCovolume]
  simp only [div_eq_mul_inv, mul_pow, inv_pow, mul_inv, inv_inv]
  ring

/-- A common ideal expansion identifies the limit with the mass, including at infinity. -/
theorem HasIdealExpansion.tendsto {z : ℕ → ℝ} {M : ℝ} (h : HasIdealExpansion.{u} z M)
    (hc : IdealCount.WeightedIdealCountStatement.{u,0,u}) : Tendsto z atTop (𝓝 M) := by
  obtain ⟨k, E, _, _, r, w, α, I, c, hr, hw, hs, hz, hM⟩ := h
  have he (i : Fin k) : Tendsto (fun n : ℕ => Real.exp (w i) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr (hw i)))
  have hh := hc E r hr (fun n i => Real.exp (w i) ^ n) he I c hs
  have hd : (∏ i, IdealCount.density (E i) (r i)) =
      ∏ i, r i ^ Module.finrank ℚ (E i) / unitBallCovolume (E i) :=
    Finset.prod_congr rfl fun i _ => idealCount_density _ (hr i).1
  rw [hd, ← hM] at hh
  exact hh.congr fun n => (hz n).symm

/-- Equidistribution and the ideal calculation of the same test determine the strip mass. -/
theorem quasiSplitGaugeVolume_of_cell (hmean : AdelicHorosphereMeanStatement.{u})
    (hc : IdealCount.WeightedIdealCountStatement.{u,0,u}) (hcell : QuasiSplitGaugeCellStatement.{u}) :
    QuasiSplitGaugeVolumeStatement.{u} := by
  intro F _ _ G d a hG hqs ha
  obtain ⟨P, U, χ, j, i, du, S, ν, K, hj, hB, hi, hdu, hS, h1, hSc, hν, hνc, hK, hKf, hKp, he⟩ :=
    hcell a hG hqs ha
  obtain ⟨D, hD⟩ := a.strip.2.2.2.2.1
  have hd := a.domain_mass hG.isSemisimple hD
  have hp : 0 < (a.m.map Subtype.val D).toReal := hd.symm ▸ a.strip.2.1
  have hm := hmean hG χ j i hj hB hi _ D a.strip.1 hD hp du S hdu hS h1 hSc ν hν hνc K hK hKf
  rw [hd] at hm
  have hc' := (he.tendsto hc).cesaro
  simp only [div_eq_inv_mul] at hm
  have ht := tendsto_nhds_unique hm hc'
  rw [← div_eq_inv_mul, div_eq_iff a.strip.2.1.ne', eq_comm] at ht
  exact mul_left_cancel₀ hKp.ne' (ht.trans (mul_one _).symm)

end Langlands.Stabilization.TwistedElliptic
