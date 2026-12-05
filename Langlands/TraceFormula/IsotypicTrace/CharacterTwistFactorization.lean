import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Mathlib.Analysis.Complex.Circle

/-!
# Trace factorization for an operator twisted by a character

Let `π` be an inner-product-preserving action of a group `A` on a Hilbert space `E` with no
closed invariant subspaces other than `⊥` and `⊤`, `ι : Gv →* A` a local subgroup as in
`Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction`, and `ρ` an irreducible admissible
representation of `Gv` occurring in `E`. For an injective bounded operator `I` with
`I ∘ π (ι y) = χ y • π (ι y) ∘ I`, where `χ` is a character of `Gv` with open kernel, there
are a bijective `Av : V → V` with `Av ∘ ρ y = χ y • ρ y ∘ Av` and one functional `C` such that
the trace of `X ∘ Y ∘ I` is `twistedDistribution Av fv * C Y`
(`exists_characterTwisted_trace_factorization`). See the paired Markdown.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.IsotypicTrace

universe uA uG uE uV uW

section Lift

variable {Gv : Type uG} [Group Gv]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (σ : Gv →* (E →L[ℂ] E))
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)
variable {V' : Type uW} [AddCommGroup V'] [Module ℂ V']

/-- A lift through an injective equivariant map inherits a covariance by a scalar
character. -/
theorem lift_characterEquivariant (j : V →ₗ[ℂ] E) (hj : ∀ y x, j (ρ y x) = σ y (j x))
    (hinj : Function.Injective j) (ρ' : Representation ℂ Gv V') (χ : Gv → ℂ)
    (Ψ : V' →ₗ[ℂ] V) (Φ : V' → E) (hΨ : ∀ x, j (Ψ x) = Φ x)
    (hΦ : ∀ y x, Φ (ρ' y x) = χ y • σ y (Φ x)) : ∀ y x, Ψ (ρ' y x) = χ y • ρ y (Ψ x) := by
  intro y x
  apply hinj
  rw [hΨ, hΦ, map_smul, hj, hΨ]

end Lift

section Main

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] [SecondCountableTopology Gv]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)

/-- **Trace factorization twisted by a character.** For an injective bounded operator `I` with
`I ∘ π (ι y) = χ y • π (ι y) ∘ I`, where `χ` is a character of `Gv` trivial on an open
subgroup, there are a bijective `Av : V → V` with `Av ∘ ρ y = χ y • ρ y ∘ Av` and one
functional `C` computing the traces of all trace-class products `X ∘ Y ∘ I`. -/
theorem exists_characterTwisted_trace_factorization (μ : Measure Gv) [μ.IsHaarMeasure]
    (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun y => π (ι y) x)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hρ : IsAdmissible ρ) (hρirr : Representation.IsIrreducible ρ)
    (j₀ : V →ₗ[ℂ] E) (hj₀ : ∀ y x, j₀ (ρ y x) = π (ι y) (j₀ x)) (hj₀0 : j₀ ≠ 0)
    (χ : Gv →* Circle) (hχ : ∃ K₀ : OpenSubgroup Gv, ∀ g ∈ K₀, χ g = 1)
    (I : E →L[ℂ] E) (hIinj : Function.Injective I)
    (hIcov : ∀ y x, I (π (ι y) x) = (χ y : ℂ) • π (ι y) (I x)) :
    ∃ Av : V →ₗ[ℂ] V, Function.Bijective Av ∧ (∀ y w, Av (ρ y w) = (χ y : ℂ) • ρ y (Av w)) ∧
      ∃ C : (E →L[ℂ] E) → ℂ, ∀ (fv : SchwartzBruhat Gv) (X Y : E →L[ℂ] E),
        (∀ x, X x = ∫ y, fv y • π (ι y) x ∂μ) →
        (∀ y x, Y (π (ι y) x) = π (ι y) (Y x)) →
        IsTraceClass (X ∘L Y ∘L I) →
        operatorTrace (X ∘L Y ∘L I) =
          Langlands.BaseChange.twistedDistribution μ ρ hρ Av fv * C Y := by
  classical
  let σ : Gv →* (E →L[ℂ] E) := π.comp ι
  have hσinner : ∀ y x x', inner ℂ (σ y x) (σ y x') = inner ℂ x x' :=
    fun y => hπinner (ι y)
  have hσnorm : ∀ y x, ‖σ y x‖ = ‖x‖ :=
    fun y => (LinearMap.norm_map_iff_inner_map_map (σ y)).2 (hσinner y)
  obtain ⟨𝒜, J, hJ, hW, htop⟩ :=
    exists_occurrence_decomposition π ι ρ hπinner hsplit hirr hρirr j₀ hj₀ hj₀0
  let W : 𝒜 → Submodule ℂ E := fun P => (LinearMap.range (J P)).topologicalClosure
  have hWc : ∀ P, CompleteSpace (W P) :=
    fun P => (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨K₀, hK₀⟩ := hχ
  -- `I` carries vectors fixed by `K` to vectors fixed by `K ⊓ K₀`.
  have hIfix : ∀ (K : OpenSubgroup Gv) (z : E), (∀ g ∈ K, σ g z = z) →
      ∀ g ∈ K ⊓ K₀, σ g (I z) = I z := by
    intro K z hz g hg
    have hgK : g ∈ K := (OpenSubgroup.mem_inf.mp hg).1
    have hgK₀ : g ∈ K₀ := (OpenSubgroup.mem_inf.mp hg).2
    have h1 := hIcov g z
    rw [hK₀ g hgK₀] at h1
    change π (ι g) (I z) = I z
    have h2 : σ g z = z := hz g hgK
    change I (σ g z) = ((1 : Circle) : ℂ) • σ g (I z) at h1
    rw [h2, Circle.coe_one, one_smul] at h1
    exact h1.symm
  have hjfix : ∀ (j : V →ₗ[ℂ] E), (∀ y x, j (ρ y x) = σ y (j x)) →
      ∀ x, ∃ K : OpenSubgroup Gv, ∀ g ∈ K, σ g (j x) = j x := by
    intro j hj x
    obtain ⟨L, hL⟩ := hρ.1 x
    exact ⟨L, fun g hg => by rw [← hj]; exact congrArg j (hL ⟨g, hg⟩)⟩
  have hinj₀ := injective_of_isIrreducible σ ρ hρirr j₀ hj₀ hj₀0
  -- The twisted intertwiner `Av` from a nonzero block of `I`.
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_of_isIrreducible ρ hρirr
  have hIj : I (j₀ v₀) ≠ 0 := fun h => hv₀ (hinj₀ (hIinj (h.trans (map_zero I).symm) |>.trans
    (map_zero j₀).symm))
  obtain ⟨P₀, z, hz, hzx⟩ := exists_inner_ne_zero _ htop (I (j₀ v₀)) hIj
  obtain ⟨hJeq₀, hJinj₀⟩ := hJ P₀
  obtain ⟨α, hα⟩ := exists_block_lift σ ρ μ hσinner hσnorm hcont hρ (J P₀) hJeq₀ hJinj₀ j₀ I
    (by
      intro x
      obtain ⟨K, hK⟩ := hjfix j₀ hj₀ x
      exact ⟨_, hIfix K _ hK⟩)
  have hαeq : ∀ y x, α (ρ y x) = (χ y : ℂ) • ρ y (α x) :=
    lift_characterEquivariant σ ρ (J P₀) hJeq₀ hJinj₀ ρ (fun y => (χ y : ℂ)) α
      (fun x => (W P₀).starProjection (I (j₀ x))) hα (by
        intro y x
        rw [hj₀, hIcov, map_smul, ← starProjection_closureRange_commute σ ρ hσinner (J P₀) hJeq₀]
        rfl)
  have hα0 : α v₀ ≠ 0 := by
    intro h
    apply hzx
    have h1 := hα v₀
    rw [h, map_zero] at h1
    have h2 : I (j₀ v₀) ∈ (W P₀)ᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      exact h1.symm
    exact h2 z hz
  have := hρirr
  have hχne : ∀ y, (χ y : ℂ) ≠ 0 := fun y => Circle.coe_ne_zero (χ y)
  have hαinj : Function.Injective α := by
    let N : Subrepresentation ρ := ⟨LinearMap.ker α, fun g v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hαeq, hv, map_zero, smul_zero]⟩
    rcases eq_bot_or_eq_top N with hN | hN
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      have : v ∈ N := hv
      rw [hN] at this
      exact this
    · exfalso
      apply hα0
      have : v₀ ∈ N := by rw [hN]; trivial
      exact this
  have hαsurj : Function.Surjective α := by
    let N : Subrepresentation ρ := ⟨LinearMap.range α, fun g v hv => by
      obtain ⟨x, rfl⟩ := hv
      refine ⟨(χ g : ℂ)⁻¹ • ρ g x, ?_⟩
      rw [map_smul, hαeq, smul_smul, inv_mul_cancel₀ (hχne g), one_smul]⟩
    rcases eq_bot_or_eq_top N with hN | hN
    · exfalso
      apply hα0
      have : α v₀ ∈ N := ⟨v₀, rfl⟩
      rw [hN] at this
      exact this
    · intro v
      have : v ∈ N := by rw [hN]; trivial
      exact this
  have hαbij : Function.Bijective α := ⟨hαinj, hαsurj⟩
  let αe : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective α hαbij
  have hαe_symm : ∀ y x, αe.symm (ρ y x) = (χ y : ℂ)⁻¹ • ρ y (αe.symm x) := by
    intro y x
    apply hαinj
    change αe (αe.symm (ρ y x)) = α ((χ y : ℂ)⁻¹ • ρ y (αe.symm x))
    rw [map_smul, hαeq, smul_smul, inv_mul_cancel₀ (hχne y), one_smul,
      LinearEquiv.apply_symm_apply]
    exact congrArg (ρ y) (αe.apply_symm_apply x).symm
  refine ⟨α, hαbij, hαeq, ?_⟩
  -- The functional.
  let coef : (E →L[ℂ] E) → 𝒜 → ℂ := fun Y P =>
    if h : ∃ c : ℂ, ∀ v, (W P).starProjection (Y (I (J P v))) = c • J P (α v)
    then h.choose else 0
  refine ⟨fun Y => ∑' P, coef Y P, ?_⟩
  intro fv X Y hX hY hB
  obtain ⟨K, -, -, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance Gv {fv} ⊤
  have hfvK : fv ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup :=
    hKf fv (by simp)
  have : Module.Finite ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K
  let H : Module.End ℂ V := Hecke.integratedAction μ ρ hρ.1 fv
  have hHK : LinearMap.range H ≤ fixedVectors ρ K.toSubgroup :=
    Hecke.integratedAction_range_le_fixedVectors μ ρ hρ.1 hfvK
  have hHαK : LinearMap.range (H ∘ₗ α) ≤ fixedVectors ρ K.toSubgroup := by
    rintro _ ⟨v, rfl⟩
    exact hHK ⟨α v, rfl⟩
  have hXj : ∀ (j : V →ₗ[ℂ] E), (∀ y x, j (ρ y x) = σ y (j x)) → ∀ v, X (j v) = j (H v) := by
    intro j hj v
    rw [hX, map_integratedAction σ ρ μ hcont hρ.1 j hj fv v]
    rfl
  apply operatorTrace_eq_mul_tsum W hW (X ∘L Y ∘L I) hB (coef Y)
  intro P
  obtain ⟨hJeq, hJinj⟩ := hJ P
  obtain ⟨β, hβ⟩ := exists_block_lift σ ρ μ hσinner hσnorm hcont hρ (J P) hJeq hJinj (J P)
    (Y ∘L I) (by
      intro x
      obtain ⟨K', hK'⟩ := hjfix (J P) hJeq x
      refine ⟨K' ⊓ K₀, fun g hg => ?_⟩
      change π (ι g) (Y (I (J P x))) = Y (I (J P x))
      rw [← hY]
      exact congrArg Y (hIfix K' _ hK' g hg))
  have hβeq : ∀ y x, β (ρ y x) = (χ y : ℂ) • ρ y (β x) :=
    lift_characterEquivariant σ ρ (J P) hJeq hJinj ρ (fun y => (χ y : ℂ)) β
      (fun x => (W P).starProjection ((Y ∘L I) (J P x))) hβ (by
        intro y x
        change (W P).starProjection (Y (I (J P (ρ y x)))) =
          (χ y : ℂ) • σ y ((W P).starProjection (Y (I (J P x))))
        rw [hJeq, hIcov, map_smul, map_smul,
          ← starProjection_closureRange_commute σ ρ hσinner (J P) hJeq]
        rw [hY]
        rfl)
  let L : V →ₗ[ℂ] V := β ∘ₗ αe.symm.toLinearMap
  have hLeq : ∀ y x, L (ρ y x) = ρ y (L x) := by
    intro y x
    change β (αe.symm (ρ y x)) = ρ y (β (αe.symm x))
    rw [hαe_symm, map_smul, hβeq, smul_smul, inv_mul_cancel₀ (hχne y), one_smul]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_commute ρ hρ hρirr L hLeq
  have hβc : ∀ v, β v = c • α v := by
    intro v
    have h := hc (α v)
    change β (αe.symm (αe v)) = c • α v at h
    rwa [LinearEquiv.symm_apply_apply] at h
  have hblock : ∀ v, (W P).starProjection (Y (I (J P v))) = c • J P (α v) := by
    intro v
    have h := hβ v
    change J P (β v) = (W P).starProjection (Y (I (J P v))) at h
    rw [← h, hβc, map_smul]
  have hcoef : coef Y P = c := by
    have h : ∃ c : ℂ, ∀ v, (W P).starProjection (Y (I (J P v))) = c • J P (α v) :=
      ⟨c, hblock⟩
    simp only [coef]
    split_ifs
    have h1 := h.choose_spec v₀
    rw [hblock v₀] at h1
    have hne : J P (α v₀) ≠ 0 := fun h0 => hα0 (hJinj (h0.trans (map_zero _).symm))
    exact (smul_left_injective ℂ hne h1).symm
  rw [hcoef]
  have hLK : LinearMap.range (c • (H ∘ₗ α)) ≤ fixedVectors ρ K.toSubgroup := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.smul_mem _ c (hHαK ⟨v, rfl⟩)
  rw [operatorTrace_compression_occurrence σ ρ μ hσinner hσnorm hcont hρ (J P) hJeq hJinj K
    (X ∘L Y ∘L I) hB
    (fun x k hk => integral_fixed σ μ hcont fv X hX K (fun k hk y => hfvK.1 ⟨k, hk⟩ y)
      (Y (I x)) k hk)
    (c • (H ∘ₗ α)) hLK (by
      intro v
      change (W P).starProjection (X (Y (I (J P v)))) = J P (c • H (α v))
      rw [integral_commute σ μ hcont fv X hX (W P).starProjection
        (starProjection_closureRange_commute σ ρ hσinner (J P) hJeq), hblock, map_smul,
        hXj (J P) hJeq, map_smul])]
  have hon : FiniteRankEnd.onSubspace (c • (H ∘ₗ α)) (fixedVectors ρ K.toSubgroup) hLK =
      c • FiniteRankEnd.onSubspace (H ∘ₗ α) (fixedVectors ρ K.toSubgroup) hHαK := by
    ext v
    rfl
  rw [hon, map_smul, smul_eq_mul, Langlands.BaseChange.twistedDistribution_apply,
    FiniteRankEnd.trace_eq_subspace _ (fixedVectors ρ K.toSubgroup) hHαK]
  rfl

end Main

end Langlands.TraceFormula.IsotypicTrace
