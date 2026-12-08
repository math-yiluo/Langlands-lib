import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction

noncomputable section

set_option autoImplicit false

universe u uV uW

namespace Langlands.TraceFormula.DiscreteSeriesSelection

open MeasureTheory HarmonicAnalysis Langlands.Global Langlands.QuotientIntegration
open Langlands.BaseChange
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open Langlands.JacquetLanglands GeneralLinear

/-- The determinant-unit cutoff of a normalized pseudo-coefficient, whose proper induced
characters vanish, selects the reference representation up to a unitary unramified twist. -/
def DeterminantSliceSpectralSelectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (v : FinitePlace K) (r : ℕ),
    letI : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
    ∀ (V : Type (max u uV uW)) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) V) (hρ : IsAdmissible ρ)
      (χ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)) →* ℂˣ),
    IsOpen (χ.ker : Set (Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)))) →
    (∀ z, ‖(χ z : ℂ)‖ = 1) →
    ∀ (μ₀ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ₀.IsHaarMeasure]
      (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
      IsPseudoCoefficient μ₀ χ ρ hρ f →
      (∀ B : BlockShape (r + 1), 2 ≤ B.length →
        ∀ (X : Type (max u uV uW)) [AddCommGroup X] [Module ℂ X]
          (Ξ : Representation ℂ (B.Levi (v.adicCompletion K)) X), IsAdmissible Ξ → Ξ.IsIrreducible →
          ∀ h : IsAdmissible (Induction.smoothInduced (B.parabolic (v.adicCompletion K))
            (Ξ.comp (B.leviProjection (v.adicCompletion K)))),
            Character.distribution μ₀ _ h f = 0) →
      IsDeterminantSliceNormalized χ ⇑f →
    ∀ (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
      (∀ g, φ g = if unitDegree v (determinant g) = 1 then f g else 0) →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion K)) W) (hπ : IsAdmissible π),
      π.IsIrreducible → IsUnitarizable π →
      (∃ ψ : UnitaryAdditiveCharacter (v.adicCompletion K), Whittaker.IsGeneric ψ r π) →
    ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure],
      Character.distribution μ π hπ φ ≠ 0 →
      ∃ η : (v.adicCompletion K)ˣ →* ℂˣ,
        (∀ t : (v.adicCompletion K)ˣ, Valued.v (t : v.adicCompletion K) = 1 → η t = 1) ∧
        (∀ t, ‖(η t : ℂ)‖ = 1) ∧ Nonempty ((twist (η.comp determinant) ρ).Equiv π)

/-- Use the trace on the cutoff to match the central characters on determinant-unit
scalars. A sum of root-of-unity twists then detects a twist with central character `χ`
on the full pseudo-coefficient, so the classification applies. -/
theorem determinantSliceSpectralSelection : DeterminantSliceSpectralSelectionStatement.{u, uV, uW} := by
  intro K _ _ v r
  let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
  have := LocalFieldTopology.generalLinear_secondCountableTopology (v.adicCompletion K) (r + 1)
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  intro V _ _ ρ hρ χ hχopen hχunit μ₀ _ f hpc hind hnorm φ hφ
  -- the determinant slice
  let δ : GeneralLinear (r + 1) (v.adicCompletion K) →* Multiplicative ℤ :=
    (unitDegree v).comp determinant
  have hδnorm : ∀ g, δ g = 1 ↔ determinantNorm (v.adicCompletion K) (r + 1) g = 1 :=
    fun g => (determinantNorm_eq_one_iff v g).symm
  have hδopen : IsOpen (δ.ker : Set (GeneralLinear (r + 1) (v.adicCompletion K))) := by
    have : (δ.ker : Set (GeneralLinear (r + 1) (v.adicCompletion K))) =
        ((determinantNorm (v.adicCompletion K) (r + 1)).ker : Set _) := by
      ext g
      exact hδnorm g
    rw [this]
    exact isOpen_determinantNorm_ker _ _
  have hδc : Continuous δ := Weil.continuous_of_open_kernel δ hδopen
  have hφcut : φ = ConcordanceLocalization.cutoff
      ((isClopen_discrete ({1} : Set (Multiplicative ℤ))).preimage hδc) f := by
    ext g
    rw [hφ, ConcordanceLocalization.cutoff_apply]
    by_cases hg : unitDegree v (determinant g) = 1 <;> simp [δ, hg]
  · intro W _ _ π hπ hirrπ hunit hgen μ _ hne
    obtain ⟨ψ, hgen⟩ := hgen
    -- the unitary central character `ω` of `π` agrees with `χ` on the central `G¹`
    obtain ⟨cπ⟩ := unitarizableCentralCharacter π hπ hirrπ hunit
    let ω := cπ.character
    have hφcov : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)), δ z = 1 →
        ∀ g, φ (z * g) = (χ z : ℂ)⁻¹ * φ g := by
      intro z hz g
      have hdet : δ ((z : GeneralLinear (r + 1) (v.adicCompletion K)) * g) = δ g := by
        rw [map_mul, hz, one_mul]
      have hzn : determinantNorm (v.adicCompletion K) (r + 1) z = 1 := (hδnorm z).mp hz
      have hφ' (g : GeneralLinear (r + 1) (v.adicCompletion K)) :
          φ g = if δ g = 1 then f g else 0 := hφ g
      rw [hφ', hφ' g, hdet]
      by_cases hg : δ g = 1
      · rw [ite_eq_left hg, ite_eq_left hg, hnorm.1 z hzn g]
      · rw [ite_eq_right hg, ite_eq_right hg, mul_zero]
    have hωχ : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)), δ z = 1 →
        ω z = χ z := by
      intro z hz
      apply Units.ext
      exact eq_of_distribution_ne_zero_of_leftCovariant μ π hπ φ z (ω z) (χ z) (χ z).ne_zero
        (hφcov z hz) (cπ.acts z) hne
    -- a central element of degree `r + 1`
    obtain ⟨a₁, ha₁⟩ := unitDegree_surjective v (Multiplicative.ofAdd (1 : ℤ))
    let s₁ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)) := scalarToCenter a₁
    have hδs₁ : δ s₁ = Multiplicative.ofAdd ((r + 1 : ℕ) : ℤ) := by
      change unitDegree v (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) a₁)) = _
      rw [Matrix.GeneralLinearGroup.det_scalar, map_pow, ha₁, Fintype.card_fin, ← ofAdd_nsmul,
        nsmul_eq_mul, mul_one]
    have hdiv : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)),
        ((r + 1 : ℕ) : ℤ) ∣ (δ z).toAdd := by
      intro z
      have hz := z.property
      simp only [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨a, ha⟩ := hz
      refine ⟨(unitDegree v a).toAdd, ?_⟩
      change (unitDegree v (Matrix.GeneralLinearGroup.det
        (z : GeneralLinear (r + 1) (v.adicCompletion K)))).toAdd = _
      rw [← ha, Matrix.GeneralLinearGroup.det_scalar, map_pow, toAdd_pow, Fintype.card_fin,
        nsmul_eq_mul]
    -- an `(r+1)`-th root `c'` of `χ(s₁)/ω(s₁)` and a primitive `(r+1)`-th root of unity
    let cc : ℂˣ := χ s₁ / ω s₁
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (cc : ℂ) (Nat.succ_pos r)
    have hc'0 : c' ≠ 0 := by
      rintro rfl
      rw [zero_pow (Nat.succ_ne_zero r)] at hc'
      exact cc.ne_zero hc'.symm
    let c'u : ℂˣ := Units.mk0 c' hc'0
    have hζ := Complex.isPrimitiveRoot_exp (r + 1) (Nat.succ_ne_zero r)
    let ζu : ℂˣ := Units.mk0 _ (hζ.ne_zero (Nat.succ_ne_zero r))
    have hζu : IsPrimitiveRoot (ζu : ℂ) (r + 1) := hζ
    have hζnorm : ‖(ζu : ℂ)‖ = 1 := hζu.norm'_eq_one (Nat.succ_ne_zero r)
    have hc'norm : ‖(c'u : ℂ)‖ = 1 := by
      have h1 : ‖(c'u : ℂ)‖ ^ (r + 1) = 1 := by
        change ‖c'‖ ^ (r + 1) = 1
        rw [← norm_pow, hc', Units.val_div_eq_div_val, norm_div, hχunit,
          cπ.norm_eq_one, div_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero r)).mp h1
    -- the characters `λ_k = (ζ^k c')^{deg}` of `K_vˣ`
    let lam : ℕ → (v.adicCompletion K)ˣ →* ℂˣ :=
      fun k => (zpowersHom ℂˣ (ζu ^ k * c'u)).comp (unitDegree v)
    have hloc : ∀ k : ℕ, IsLocallyConstant fun g : GeneralLinear (r + 1) (v.adicCompletion K) =>
        (((zpowersHom ℂˣ (ζu ^ k * c'u)).comp δ g : ℂˣ) : ℂ) := fun k =>
      (IsLocallyConstant.of_discrete
        (fun m : Multiplicative ℤ => ((zpowersHom ℂˣ (ζu ^ k * c'u) m : ℂˣ) : ℂ))).comp_continuous
        hδc
    have hker : ∀ k : ℕ, IsOpen (((lam k).comp (determinant (n := r + 1))).ker :
        Set (GeneralLinear (r + 1) (v.adicCompletion K))) := by
      intro k
      apply Subgroup.isOpen_mono _ hδopen
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      change zpowersHom ℂˣ (ζu ^ k * c'u) (δ g) = 1
      rw [hg, map_one]
    -- lift `π` to the carrier universe of the classification
    let πL := universeLiftRepresentation.{uV} π
    have eπ : π.Equiv πL := universeLiftEquiv π
    have hπL : IsAdmissible πL := (isAdmissible_universeLift_iff π).mpr hπ
    have hirrπL : πL.IsIrreducible := (isIrreducible_universeLift_iff π).mpr hirrπ
    have hgenL : Whittaker.IsGeneric ψ r πL := (Whittaker.isGeneric_iff_of_equiv ψ r eπ).mp hgen
    have hneL : Character.distribution μ πL hπL φ ≠ 0 := by
      rwa [← Character.distribution_eq_of_equiv μ hπ hπL eπ]
    -- `(r+1) φ = ∑_k λ_k(det) f`, so some twist of `π` has nonvanishing character at `f`
    have hf : ∀ g, f g ≠ 0 → ((r + 1 : ℕ) : ℤ) ∣ (δ g).toAdd → δ g = 1 := by
      intro g hfg hj
      obtain ⟨j, hj⟩ := hj
      have h1 : δ (((s₁ ^ (-j) : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K))) :
          GeneralLinear (r + 1) (v.adicCompletion K)) * g) = 1 := by
        apply Multiplicative.toAdd.injective
        rw [map_mul, Subgroup.coe_zpow, map_zpow, hδs₁, toAdd_mul, toAdd_zpow, hj, toAdd_ofAdd,
          toAdd_one, smul_eq_mul]
        ring
      exact (hδnorm g).mpr (hnorm.2 _ g hfg ((hδnorm _).mp h1))
    have hsum := congrArg (Character.distribution μ πL hπL)
      (sum_weightedTest_eq_smul_cutoff δ hδc hζu c'u hloc f hf)
    rw [← hφcut, map_sum, map_smul, smul_eq_mul] at hsum
    have hsum_ne : ∑ k ∈ Finset.range (r + 1), Character.distribution μ πL hπL
        (Character.weightedTest ((zpowersHom ℂˣ (ζu ^ k * c'u)).comp δ) (hloc k) f) ≠ 0 := by
      rw [hsum]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) hneL
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    let σ := twist ((lam k).comp (determinant (n := r + 1))) πL
    have hσ : IsAdmissible σ := (isAdmissible_twist_iff _ πL (hker k)).mpr hπL
    have hσirr : σ.IsIrreducible := (isIrreducible_twist_iff _ πL).mpr hirrπL
    have hσne : Character.distribution μ₀ σ hσ f ≠ 0 := by
      apply distribution_ne_zero_of_haar μ μ₀ σ hσ f
      have h := Character.distribution_twist_weightedTest μ πL hπL ((lam k).comp (determinant (n := r + 1))) (hloc k)
        hσ f
      rw [h]
      exact hk
    -- the central character of `σ` is `χ`
    have hΛs₁ : ((lam k).comp (determinant (n := r + 1))) (s₁ : GeneralLinear (r + 1)
        (v.adicCompletion K)) * ω s₁ = χ s₁ := by
      change zpowersHom ℂˣ (ζu ^ k * c'u) (δ s₁) * ω s₁ = χ s₁
      have hζ1 : ζu ^ (r + 1) = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact hζu.pow_eq_one)
      have hc'1 : c'u ^ (r + 1) = cc := Units.ext (by
        rw [Units.val_pow_eq_pow_val]
        exact hc')
      rw [hδs₁, zpowersHom_apply, toAdd_ofAdd, zpow_natCast, mul_pow, ← pow_mul, mul_comm k,
        pow_mul, hζ1, one_pow, one_mul, hc'1, div_mul_cancel]
    have hcentral : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)),
        ((lam k).comp (determinant (n := r + 1))) (z : GeneralLinear (r + 1)
          (v.adicCompletion K)) * ω z = χ z := by
      intro z
      obtain ⟨j, hj⟩ := hdiv z
      obtain ⟨z₀, hz₀, rfl⟩ : ∃ z₀ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion K)),
          δ z₀ = 1 ∧ z = z₀ * s₁ ^ j := by
        refine ⟨z * s₁ ^ (-j), ?_, ?_⟩
        · apply Multiplicative.toAdd.injective
          rw [Subgroup.coe_mul, map_mul, Subgroup.coe_zpow, map_zpow, hδs₁, toAdd_mul, toAdd_zpow,
            hj, toAdd_ofAdd, toAdd_one, smul_eq_mul]
          ring
        · rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      have hΛz₀ : ((lam k).comp (determinant (n := r + 1))) (z₀ : GeneralLinear (r + 1)
          (v.adicCompletion K)) = 1 := by
        change zpowersHom ℂˣ (ζu ^ k * c'u) (δ z₀) = 1
        rw [hz₀, map_one]
      rw [Subgroup.coe_mul, Subgroup.coe_zpow, map_mul, map_zpow, map_mul, map_zpow, map_mul,
        map_zpow, hΛz₀, hωχ z₀ hz₀, ← hΛs₁, mul_zpow, one_mul]
      ac_rfl
    have hσcc : HasCentralCharacterRep σ χ := by
      intro z w
      apply ULift.ext
      change ((((lam k).comp (determinant (n := r + 1))) (z : GeneralLinear (r + 1)
          (v.adicCompletion K)) : ℂˣ) : ℂ) • (π z w.down) = (χ z : ℂ) • w.down
      rw [cπ.acts z w.down, smul_smul, ← Units.val_mul, hcentral z]
    -- classification: `σ` is equivalent to the lift of `ρ`
    have K1 := nonempty_equiv_of_distribution_ne_zero.{max uV uW, u}
      (CompletionPadic.topologicalData v) r V ρ hρ χ hχopen hχunit
    obtain ⟨e⟩ := @K1 μ₀ (by exact (inferInstance : μ₀.IsHaarMeasure)) f hpc hind
      (ULift.{uV} W) _ _ σ hσ hσirr
      ⟨ψ, isGeneric_twist_of_isOpen_ker (CompletionPadic.topologicalData v) ψ (lam k) πL (hker k)
        hgenL⟩ hσcc hσne
    -- conclusion with the unramified unitary character `λ_k⁻¹`
    have hnormu : ‖((ζu ^ k * c'u : ℂˣ) : ℂ)‖ = 1 := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hζnorm, hc'norm, one_pow,
        one_mul]
    refine ⟨(lam k)⁻¹, ?_, ?_, ?_⟩
    · intro t ht
      rw [MonoidHom.inv_apply, inv_eq_one]
      change zpowersHom ℂˣ (ζu ^ k * c'u) (unitDegree v t) = 1
      rw [(unitDegree_eq_one_iff v t).mpr ht, map_one]
    · intro t
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
      change ‖((zpowersHom ℂˣ (ζu ^ k * c'u) (unitDegree v t) : ℂˣ) : ℂ)‖⁻¹ = 1
      rw [zpowersHom_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hnormu, one_zpow, inv_one]
    · exact ⟨(twistEquiv ((lam k)⁻¹.comp (determinant (n := r + 1))) e.symm).trans
        ((equivOfRepresentationEq
          (twist_inv_twist ((lam k).comp (determinant (n := r + 1))) πL)).trans eπ.symm)⟩

end Langlands.TraceFormula.DiscreteSeriesSelection
