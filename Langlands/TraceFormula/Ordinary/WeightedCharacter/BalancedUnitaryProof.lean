import Langlands.TraceFormula.Ordinary.WeightedCharacter.BalancedUnitary

/-! # From generic norm and composition identities to unitary families -/

noncomputable section
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w t

theorem norm_polarScale_sq (s : ℂ) : ‖polarScale s‖ ^ 2 = ‖s‖ := by
  rw [polarScale, Complex.norm_cpow_real, norm_mul, Complex.norm_conj, ← sq,
    ← Real.rpow_two ‖s‖, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem polarScale_ne_zero {s : ℂ} (hs : s ≠ 0) : polarScale s ≠ 0 := by
  intro h
  have he := norm_polarScale_sq s
  simp [h] at he
  exact norm_ne_zero_iff.mpr hs he.symm

theorem analyticAt_polarScale {s : ℂ} (hs : s ≠ 0) : AnalyticAt ℝ polarScale s := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z ^ ((1 / 4 : ℝ) : ℂ)) (s * conj s) := by
    refine analyticAt_id.cpow analyticAt_const ?_
    change s * conj s ∈ Complex.slitPlane
    rw [Complex.mul_conj, Complex.ofReal_mem_slitPlane, Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hs) 2
  have hc : AnalyticAt ℝ (fun z : ℂ => conj z) s :=
    Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _
  exact ha.restrictScalars.comp_of_eq (analyticAt_id.mul hc) rfl

theorem balancedUnitary : BalancedUnitaryStatement.{u,v,w,t} := by
  intro X _ V _ _ _ W _ _ σ A B hσ hA hB D hD hn hr
  have hn' : ∀ x v, ‖σ x‖ * ‖A x v‖ ^ 2 = ‖v‖ ^ 2 := fun x v =>
    congrFun (Continuous.ext_on hD (hσ.norm.mul ((hA v).norm.pow 2))
      (continuous_const (y := ‖v‖ ^ 2)) fun y hy => hn y hy v) x
  have hs : ∀ x, σ x ≠ 0 := by
    intro x hx
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have he := hn' x v
    simp [hx] at he
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv) he.symm
  have hu : ∀ x, polarScale (σ x) ≠ 0 := fun x => polarScale_ne_zero (hs x)
  have hc : Continuous fun x => polarScale (σ x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (analyticAt_polarScale (hs x)).continuousAt.comp (hσ.continuousAt)
  let F := fun x => polarScale (σ x) • A x
  let G := fun x => (σ x / polarScale (σ x)) • B x
  have hF : ∀ v, Continuous fun x => F x v := fun v => hc.smul (hA v)
  have hG : ∀ w, Continuous fun x => G x w := fun w => (hσ.div hc hu).smul (hB w)
  have hnorm : ∀ x v, ‖F x v‖ = ‖v‖ := by
    intro x v
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show F x = polarScale (σ x) • A x from rfl, LinearMap.smul_apply,
      norm_smul, mul_pow, norm_polarScale_sq, hn']
  let T := fun x => (⟨F x, hnorm x⟩ : V →ₗᵢ[ℂ] W)
  have he : ∀ x w, T x (G x w) = w := by
    intro x w
    have ht : Continuous fun y => T y (G y w) := by
      have hT : ∀ v, Continuous fun y => T y v := hF
      refine continuous_iff_continuousAt.mpr fun y => ((hT (G y w)).tendsto y).congr_dist ?_
      simpa only [LinearIsometry.dist_map, dist_comm] using
        tendsto_iff_dist_tendsto_zero.mp ((hG w).tendsto y)
    refine congrFun (Continuous.ext_on hD ht (continuous_const (y := w)) ?_) x
    intro y hy
    change polarScale (σ y) • A y ((σ y / polarScale (σ y)) • B y w) = w
    rw [map_smul, smul_smul, mul_div_cancel₀ _ (hu y), hr y hy]
  let U := fun x => LinearIsometryEquiv.ofSurjective (T x) (fun w => ⟨G x w, he x w⟩)
  have hi : ∀ x, (U x).symm.toLinearIsometry.toLinearMap = G x :=
    fun x => LinearMap.ext fun w => (U x).symm_apply_eq.mpr (he x w).symm
  have hie : ∀ x w, (U x).symm w = G x w := fun x w => LinearMap.congr_fun (hi x) w
  refine ⟨U, ⟨fun x => ⟨hs x, ?_, rfl, hi x⟩, hF, ?_, ?_⟩, ?_⟩
  · rw [polarPhase, norm_div, norm_pow, norm_polarScale_sq, div_self (norm_ne_zero_iff.mpr (hs x))]
  · simp_rw [hie]
    exact hG
  · intro E _ _ f y hsa ha hb
    have hua : AnalyticAt ℝ (fun z => polarScale (σ (f z))) y :=
      (analyticAt_polarScale (hs (f y))).comp_of_eq hsa rfl
    refine ⟨hsa.div (hua.pow 2) (pow_ne_zero 2 (hu (f y))),
      fun v => hua.fun_smul (ha v), ?_⟩
    simp_rw [hie]
    exact fun w => (hsa.div hua (hu (f y))).fun_smul (hb w)
  · intro U' hU'
    funext x
    exact LinearIsometryEquiv.ext fun v => LinearMap.congr_fun (hU'.1 x).2.2.1 v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
