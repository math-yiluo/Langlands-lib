import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeil

/-! # Finite geometric unfolding for SL₂ from the ordinary Weyl formula -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Filter

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The ordinary Weyl formula, with the elliptic contribution left on the group. -/
def IsWeylIntegral : Prop :=
  ∀ ψ : G → ℂ, Integrable ψ dg →
    (∫ x, ψ x ∂dg) = (∫ x in ellipticSet F, ψ x ∂dg) +
      (1 / 2 : ℂ) * ∫ γ : diagonal F, (normalizedAbs F (discriminant F γ) : ℂ) *
        ∫ q, ψ (q.out * γ.val * q.out⁻¹) ∂dq ∂dt

/-- Integrate the second test over the conjugating variable at the finite cutoff. -/
def truncatedConjugacy (f₁ f₂ : G → ℂ) (T : ℝ) (x : G) : ℂ :=
  ∫ y, f₁ x * conj (f₂ (y⁻¹ * x * y)) * (truncationData F).truncation T y ∂dg

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem conjugate_weil (x y : G) (γ t : diagonal F) :
    (x * t.val * y⁻¹)⁻¹ * (x * γ.val * x⁻¹) * (x * t.val * y⁻¹) = y * γ.val * y⁻¹ := by
  have hc : γ.val * t.val = t.val * γ.val := congrArg Subtype.val (diagonal_mul_comm γ t)
  calc
    _ = y * t.val⁻¹ * (γ.val * t.val) * y⁻¹ := by group
    _ = _ := by rw [hc]; group

theorem truncatedConjugacy_split (hw : IsWeilQuotient F dg dt dq) (f₁ : G → ℂ)
    {f₂ : G → ℂ} (h₂ : Continuous f₂) (T : lattice F) (γ : diagonal F) (q₁ : Q) :
    truncatedConjugacy dg f₁ f₂ T (q₁.out * γ.val * q₁.out⁻¹) =
      ∫ q₂, orbitalDensity f₁ f₂ γ (q₁, q₂) * orbitalCutoff dt T (q₁, q₂) ∂dq := by
  let x := q₁.out * γ.val * q₁.out⁻¹
  let φ := fun y : G => f₁ x * conj (f₂ (y⁻¹ * x * y)) * (truncationData F).truncation T y
  have hi : Integrable φ dg := by
    have ht := continuous_truncation (F := F) T
    have hc : Continuous φ := by unfold φ; fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_truncationSet T)
    intro y hy
    by_contra hn
    exact hy (by simp only [φ, TruncationData.truncation_apply, ite_eq_right hn, mul_zero])
  refine (integral_weil_inv dg dt dq hw q₁.out hi).trans ?_
  apply integral_congr_ae
  filter_upwards with q₂
  rw [orbitalCutoff, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [φ, x, conjugate_weil, orbitalDensity]

variable [SigmaFinite dt] [SigmaFinite dq]

theorem splitTruncation_eq_weyl (hw : IsWeilQuotient F dg dt dq) (f₁ : G → ℂ)
    {f₂ : G → ℂ} (h₂ : Continuous f₂) (T : lattice F)
    (hs : Integrable (fun z => splitDensity f₁ f₂ z * orbitalCutoff dt T z.2)
      (dt.prod (dq.prod dq))) :
    splitTruncation dt dq f₁ f₂ T =
      ∫ γ : diagonal F, (normalizedAbs F (discriminant F γ) : ℂ) *
        ∫ q, truncatedConjugacy dg f₁ f₂ T (q.out * γ.val * q.out⁻¹) ∂dq ∂dt := by
  rw [splitTruncation, integral_prod _ hs]
  apply integral_congr_ae
  filter_upwards [hs.prod_right_ae] with γ hγ
  rw [integral_prod _ hγ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q₁
  rw [truncatedConjugacy_split dg dt dq hw f₁ h₂, ← integral_const_mul]
  simp only [splitDensity, mul_assoc]

/-- At each lattice parameter the central kernel unfolds by Weyl integration and Fubini. -/
theorem truncatedKernel_eq_unfolded (hw : IsWeilQuotient F dg dt dq) (hW : IsWeylIntegral dg dt dq)
    {ζ : Subgroup.center G →* Circle} {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hk : HasCompactSupport f₁)
    (he₁ : IsEquivariant (Subgroup.center G) ζ f₁) (he₂ : IsEquivariant (Subgroup.center G) ζ f₂)
    (T : lattice F) (hs : Integrable (fun z => splitDensity f₁ f₂ z * orbitalCutoff dt T z.2)
      (dt.prod (dq.prod dq))) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    truncatedKernel ν ν (truncationData F) f₁ f₂ T = unfoldedGeometric dg dt dq f₁ f₂ T := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have hi := integrable_groupDensity dg h₁ h₂ hk T
  have hi' : Integrable (fun z : G × G => ellipticDensity f₁ f₂ z *
      (truncationData F).truncation T z.2) ((dg.restrict (ellipticSet F)).prod dg) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.restrict
  refine (truncatedKernel_eq_groupTruncation dg h₁ h₂ hk he₁ he₂ T).trans ?_
  refine (hW (truncatedConjugacy dg f₁ f₂ T) hi.integral_prod_left).trans ?_
  rw [unfoldedGeometric, splitTruncation_eq_weyl dg dt dq hw f₁ h₂ T hs,
    ellipticTruncation, integral_prod _ hi']
  rfl

variable {ℓ : ℝ}
local notation "v" => orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume))

/-- Geometric constant term from ordinary Weyl integration and three absolute integrals. -/
theorem geometricSide_of_weyl (hw : IsWeilQuotient F dg dt dq) (hW : IsWeylIntegral dg dt dq)
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    {ζ : Subgroup.center G →* Circle} {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hk : HasCompactSupport f₁)
    (he₁ : IsEquivariant (Subgroup.center G) ζ f₁) (he₂ : IsEquivariant (Subgroup.center G) ζ f₂)
    (he : Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg))
    (hf : Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)))
    (hv : Integrable (fun z => splitDensity f₁ f₂ z * (v z.2 : ℂ)) (dt.prod (dq.prod dq)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂ =
      geometricSide F dg dt dq f₁ f₂ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  apply geometricSide_of_unfolding dg dt dq ht hℓ hΛ hU _ f₁ f₂ he hf hv hδ hδ'
  have hi := (splitTruncation_hasConstantTerm dt dq hℓ hΛ hU ht f₁ f₂ hf hv hδ hδ').1
  exact Eventually.of_forall fun T =>
    truncatedKernel_eq_unfolded dg dt dq hw hW h₁ h₂ hk he₁ he₂ T (hi T)

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
