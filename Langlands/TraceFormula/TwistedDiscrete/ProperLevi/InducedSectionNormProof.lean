import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionNormStatement
import Langlands.Global.AdelicInducedPairingCompactChange

/-! # The weighted norm of continuous normalized inducing sections -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open Filter hiding map
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions
open LeftCosetSpace InducedInnerProductIntegrable InducedInnerProductSesquilinear
  InducedPairingCompactChange ParabolicIwasawaMeasure

/-- Fatou applied to sums gives strong continuity of a pointwise continuous
family of constant `L²` norm. -/
private theorem continuous_toLp_of_constant_norm {X A : Type*} [TopologicalSpace X]
    [SequentialSpace X] [MeasurableSpace A] {μ₁ : Measure A} (f : X → A → ℂ)
    (hf : ∀ x, MemLp (f x) 2 μ₁) (hc : ∀ a, Continuous (fun x => f x a))
    (he : ∀ x y, eLpNorm (f x) 2 μ₁ = eLpNorm (f y) 2 μ₁) :
    Continuous (fun x => (hf x).toLp (f x)) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  let v (y : X) := (hf y).toLp (f y)
  have hsum : Tendsto (fun n => eLpNorm (f (u n) + f x) 2 μ₁) atTop
      (𝓝 (eLpNorm (f x + f x) 2 μ₁)) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · exact Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun n => ((hf (u n)).add (hf x)).aestronglyMeasurable) _
        ((hf x).add (hf x)).aestronglyMeasurable
        (ae_of_all _ fun a => (((hc a).tendsto x).comp hu).add tendsto_const_nhds)
    · refine limsup_le_of_le (h := Eventually.of_forall fun n => ?_)
      refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
      rw [he (u n) x, ← two_smul ℂ (f x), eLpNorm_const_smul]
      rw [← ofReal_norm, Complex.norm_two]
      norm_num [two_mul]
  have hs : Tendsto (fun n => ‖v (u n) + v x‖) atTop (𝓝 ‖v x + v x‖) := by
    simpa only [v, ← MemLp.toLp_add, Lp.norm_toLp, Function.comp_def] using
      (ENNReal.tendsto_toReal ((hf x).add (hf x)).eLpNorm_ne_top).comp hsum
  have hdiff (y : X) : ‖v y - v x‖ ^ 2 =
      2 * (‖v x‖ ^ 2 + ‖v x‖ ^ 2) - ‖v y + v x‖ ^ 2 := by
    have hv : ‖v y‖ = ‖v x‖ := by simp only [v, Lp.norm_toLp, he y x]
    rw [eq_sub_iff_add_eq, add_comm, parallelogram_law_with_norm ℂ, hv]
  have hd : Tendsto (fun n => ‖v (u n) - v x‖ ^ 2) atTop (𝓝 (‖v x - v x‖ ^ 2)) := by
    simp only [hdiff]
    exact tendsto_const_nhds.sub (hs.pow 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Real.sqrt_zero, v, Function.comp_def] using hd.sqrt

/-- Pass equality of complex integrals of nonnegative real functions, together
with equivalence of integrability, to the extended integral. -/
private theorem lintegral_of_complex_integrals {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ₁ : Measure X} {ν : Measure Y} {f : X → ℝ} {g : Y → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (hi : Integrable (fun x => (f x : ℂ)) μ₁ ↔ Integrable (fun y => (g y : ℂ)) ν)
    (he : (∫ x, (f x : ℂ) ∂μ₁) = ∫ y, (g y : ℂ) ∂ν) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ₁) = ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
  have hfi : Integrable f μ₁ ↔ Integrable g ν :=
    Integrable.iff_ofReal.trans (hi.trans Integrable.iff_ofReal.symm)
  have hf' : 0 ≤ᵐ[μ₁] f := ae_of_all _ hf₀
  have hg' : 0 ≤ᵐ[ν] g := ae_of_all _ hg₀
  by_cases h : Integrable f μ₁
  · rw [← ofReal_integral_eq_lintegral_ofReal h hf',
      ← ofReal_integral_eq_lintegral_ofReal (hfi.mp h) hg']
    rw [integral_complex_ofReal, integral_complex_ofReal] at he
    exact congrArg ENNReal.ofReal (Complex.ofReal_injective he)
  · exact (not_ne_iff.mp (mt (lintegral_ofReal_ne_top_iff_integrable
      hf.aestronglyMeasurable hf').mp h)).trans (not_ne_iff.mp (mt
      (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg').mp
        (mt hfi.mpr h))).symm

private theorem lintegral_out_right {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [LocallyCompactSpace H] [PolishSpace H]
    (Γ : Subgroup H) (hd : IsDiscrete (Γ : Set H)) (ν : Measure H)
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (w : H → ℝ)
    (hi : ∀ d ∈ Γ, ∀ m, w (d * m) = w m) (b : H) :
    (∫⁻ q : LeftCosetSpace Γ, ENNReal.ofReal (w (q.out * b)) ∂discreteQuotientMeasure Γ hd ν) =
      ∫⁻ q : LeftCosetSpace Γ, ENNReal.ofReal (w q.out) ∂discreteQuotientMeasure Γ hd ν := by
  let : BorelSpace (LeftCosetSpace Γ) := discreteQuotientBorelSpace Γ hd
  have ht := measurePreserving_rightTranslate_discrete Γ hd ν b
  rw [← ht.lintegral_comp_emb (rightTranslateHomeomorph Γ b).toMeasurableEquiv.measurableEmbedding
    (fun q : LeftCosetSpace Γ => ENNReal.ofReal (w q.out))]
  apply lintegral_congr
  intro q
  have hq : rightTranslate Γ b q = mk Γ (q.out * b) :=
    congrArg (rightTranslate Γ b) (Quotient.out_eq q).symm
  rw [hq, out_mk_of_invariant Γ w hi]

section Quotient

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} {iU : U ⟶ P} {l : M ⟶ P}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
  {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) {β : (Fin n → ℝ) → ℝ}

local notation "Gₐ" => AdelicGroupPoints F G
local notation "Mₐ" => AdelicGroupPoints F M
local notation "mG" => (fun m => map F P G p (map F M P l m))
local notation "Hₘ" => (fun m => parameterCoordinates F P e (characterLog F P (map F M P l m)))
local notation "κ" => compactHaarProbability F G K hK.isCompact
local notation "νₘ" => discreteQuotientMeasure (rationalSubgroup F M) (isDiscrete_rationalSubgroup F M) μM

open PositiveRealTorus
open RestrictionSplitCentre hiding rationalSubgroup

private theorem central_height (hl : IsRationalLeviSubgroup l) (z : Fin n → ℝ) :
    ∃ b : Mₐ, b ∈ canonicalSubgroup F M ∧ (∀ m : Mₐ, Commute b m) ∧ Hₘ b = z := by
  have hi := canonical_characterRestrict_injective F M centralSplitTorusCharacter
    hl.isConnectedReductive
  have := canonical_finiteIndex F M hl.isConnectedReductive
  have hs := isSplitComponent_canonicalComponent F M
  obtain ⟨I, hI, ⟨e₀⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := (InducedInnerProductGram.torusCoordinateHomeomorph l e (canonicalTorus F M)
    (canonicalComponent F M) hi I e₀ hl).surjective z
  exact ⟨_, mem_canonicalSubgroup_positivePointMap a,
    positivePointMap_commute F M _ _ hs.1.2 a,
    (InducedInnerProductGram.torusCoordinateHomeomorph_apply l e _ _ hi I e₀ hl a).symm.trans ha⟩

/-- The inner integral of the weighted square is invariant under shifts in the
height variable, even when the integral is infinite. -/
private theorem shift_inner (hl : IsRationalLeviSubgroup l) {φ : Gₐ → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (hs : IsSplitComponentEquivariant p l φ) (g : Gₐ) (z : Fin n → ℝ) (β : (Fin n → ℝ) → ℝ) :
    (∫⁻ q : RationalQuotient F M,
      ENNReal.ofReal (β (Hₘ q.out + z) * normWeight p l φ g q.out) ∂νₘ) =
    ∫⁻ q : RationalQuotient F M,
      ENNReal.ofReal (β (Hₘ q.out) * normWeight p l φ g q.out) ∂νₘ := by
  obtain ⟨b, hb, hc, hz⟩ := central_height e hl z
  let : μM.IsMulRightInvariant := by
    let : (Measure.haar : Measure Mₐ).IsMulRightInvariant :=
      adelicHaarUnimodularity.2 F M hl.isConnectedReductive
    rw [Measure.isMulLeftInvariant_eq_smul μM (Measure.haar : Measure Mₐ)]
    infer_instance
  have hφ₀ : IsLeftInvariantUnder F G (parabolicLeviRationalImage F p l) φ :=
    fun x hx => hφ x (Subgroup.mem_sup_right hx)
  let w := fun m : Mₐ => β (Hₘ m) * normWeight p l φ g m
  have hi : ∀ d ∈ rationalSubgroup F M, ∀ m, w (d * m) = w m := by
    intro d hd m
    dsimp only [w]
    rw [characterLog_map_rational_mul l hd, normWeight_rational_mul hφ₀ hd]
  refine Eq.trans ?_ (lintegral_out_right _ (isDiscrete_rationalSubgroup F M) μM w hi b)
  apply lintegral_congr
  intro q
  dsimp only [w]
  change parameterCoordinates F P e (characterLog F P (map F M P l b)) = z at hz
  rw [← (hc q.out).eq, normWeight_splitComponent_mul hs hb, map_mul, characterLog_mul,
    parameterCoordinates_add, hz, add_comm]

/-- Expand the density in the weighted norm of a translated restriction. -/
private theorem restriction_sq (hβ : Continuous β) (hβ₀ : ∀ z, 0 ≤ β z) {φ : Gₐ → ℂ}
    (hc : Continuous φ) (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (y : Gₐ) :
    eLpNorm (inducedRestriction K p l (fun g => φ (g * y))) 2
      (inducedL2Measure K hK.isCompact l μM e β) ^ 2 =
    ∫⁻ k : K, ∫⁻ q : RationalQuotient F M,
      ENNReal.ofReal (β (Hₘ q.out) * normWeight p l φ (k.val * y) q.out) ∂νₘ ∂κ := by
  let f := inducedRestriction K p l (fun g => φ (g * y))
  have hf : Continuous f := by
    apply continuous_out_of_invariant _ (fun (k : K) m => φ (mG m * k.val * y))
    · exact hc.comp ((continuous_point p l continuous_fst.subtype_val continuous_snd).mul
        continuous_const)
    · intro k d hd m
      dsimp only
      rw [mul_assoc, mul_assoc, form_rational_mul hφ hd]
  let D := fun z : K × RationalQuotient F M => ENNReal.ofReal (inducedWeight l e β z.2.out)
  have hD : Measurable D :=
    ENNReal.measurable_ofReal.comp ((measurable_inducedWeight_out l e β hβ).comp measurable_snd)
  let ν := (κ).prod νₘ
  have hsq : eLpNorm f 2 (ν.withDensity D) ^ 2 =
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂ν.withDensity D := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
      eLpNorm_nnreal_pow_eq_lintegral («μ» := ν.withDensity D) two_ne_zero hf.aestronglyMeasurable
  have hm : Measurable (fun z => ‖f z‖ₑ ^ 2) := hf.enorm.measurable.pow_const 2
  rw [lintegral_withDensity_eq_lintegral_mul ν hD hm,
    lintegral_prod _ (hD.mul hm).aemeasurable] at hsq
  refine hsq.trans (lintegral_congr fun k => lintegral_congr fun q => ?_)
  simp only [Pi.mul_apply, f, inducedRestriction, D, inducedWeight, normWeight]
  rw [mul_assoc, ← mul_assoc (β _) _ _, ENNReal.ofReal_mul (mul_nonneg (hβ₀ _) (norm_nonneg _)),
    ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

variable [IsAffineHom G.X.hom] [IsAffine U.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion (iU ≫ p).hom.hom.left] [IsIso (subgroupMultiplication l iU)]

/-- The Iwasawa integration formula for a nonnegative continuous function,
with the radical quotient integrated out. -/
private theorem lintegral_quotient (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hμ : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
    (w : Gₐ → ℝ) (hw : Continuous w) (h₀ : ∀ g, 0 ≤ w g)
    (hi : ∀ d ∈ parabolicQuotientSubgroup F p iU l, ∀ g, w (d * g) = w g) :
    (∫⁻ q : LeftCosetSpace (principalParabolic p), ENNReal.ofReal (w q.out)
      ∂principalParabolicMeasure p) =
    ∫⁻ k : K, ∫⁻ q : RationalQuotient F M,
      ENNReal.ofReal (inverseModulus l q.out * w (mG q.out * k.val)) ∂νₘ ∂κ := by
  let : BorelSpace (LeftCosetSpace (principalParabolic p)) :=
    discreteQuotientBorelSpace _ (principalParabolic_discrete p)
  have hq := continuous_out (principalParabolic p) w hw (fun d hd => hi d
    (mem_parabolicQuotientSubgroup_of_rational_range iU l hU hd.1 hd.2))
  let W := fun z : K × RationalQuotient F M =>
    inverseModulus l z.2.out * w (mG z.2.out * z.1.val)
  have hW : Continuous W := by
    apply continuous_out_of_invariant _ (fun (k : K) m => inverseModulus l m * w (mG m * k.val))
    · exact ((continuous_inverseModulus l).comp continuous_snd).mul
        (hw.comp (continuous_point p l continuous_fst.subtype_val continuous_snd))
    · intro k d hd m
      have hd' := map_map_mem_parabolicQuotientSubgroup p iU l hd
      obtain ⟨x, rfl⟩ := hd
      dsimp only
      rw [inverseModulus_rational_mul, map_mul, map_mul, mul_assoc, hi _ hd']
  have hW₀ : ∀ z, 0 ≤ W z := fun z => mul_nonneg (norm_nonneg _) (h₀ _)
  obtain ⟨hI, hE⟩ := quotientIwasawa p iU l hK.isCompact μM hU hμ (fun g => (w g : ℂ))
    (Complex.continuous_ofReal.comp hw) (fun d hd g => congrArg Complex.ofReal (hi d hd g))
  have hcast : (fun z : K × RationalQuotient F M =>
      (inverseModulus l z.2.out : ℂ) * (w (mG z.2.out * z.1.val) : ℂ)) =
      fun z => (W z : ℂ) := by funext z; exact (Complex.ofReal_mul _ _).symm
  rw [hcast] at hI hE
  exact (lintegral_of_complex_integrals hq.measurable hW.measurable (fun q => h₀ _) hW₀ hI hE).trans
    (lintegral_prod _ hW.measurable.ennreal_ofReal.aemeasurable)

/-- Right translation of the whole height-weighted square on the rational
parabolic quotient computes the norm of the translated section. -/
private theorem norm_sq_on_quotient (hG : IsConnectedReductive G)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hμ : IsIwasawaCompatibleMeasure K hK.isCompact p iU l μM)
    (hβ : Continuous β) (hβ₀ : ∀ z, 0 ≤ β z) {φ : Gₐ → ℂ} (hc : Continuous φ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (hs : IsSplitComponentEquivariant p l φ) (y : Gₐ) :
    eLpNorm (inducedRestriction K p l (fun g => φ (g * y))) 2
      (inducedL2Measure K hK.isCompact l μM e β) ^ 2 =
    ∫⁻ q : LeftCosetSpace (principalParabolic p),
      ENNReal.ofReal (β (hK.heightCoordinates e q.out) * ‖φ q.out‖ ^ 2)
        ∂principalParabolicMeasure p := by
  let w := fun g => β (hK.heightCoordinates e g) * ‖φ g‖ ^ 2
  have hw : Continuous w := (hβ.comp (hK.continuous_heightCoordinates e)).mul (hc.norm.pow 2)
  have hi : ∀ d ∈ parabolicQuotientSubgroup F p iU l, ∀ g, w (d * g) = w g := by
    intro d hd g
    simp only [w, IsIwasawaCompact.heightCoordinates,
      hK.height_leftInvariant_parabolic iU l hU.1.isUnipotent d hd, hφ d hd]
  have hp : ∀ d ∈ principalParabolic p, ∀ g, w (d * g) = w g := fun d hd =>
    hi d (mem_parabolicQuotientSubgroup_of_rational_range iU l hU hd.1 hd.2)
  let : (Measure.haar : Measure Gₐ).IsMulRightInvariant := adelicHaarUnimodularity.2 F G hG
  refine Eq.trans ?_ (lintegral_out_right _ (principalParabolic_discrete p) Measure.haar w hp y)
  have hi' : ∀ d ∈ parabolicQuotientSubgroup F p iU l, ∀ g, w (d * g * y) = w (g * y) := by
    intro d hd g
    rw [mul_assoc, hi _ hd]
  rw [restriction_sq hK μM e hβ hβ₀ hc hφ]
  refine Eq.trans ?_ (lintegral_quotient hK μM hU hμ (fun g => w (g * y))
    (hw.comp (continuous_id.mul continuous_const))
    (fun _ => mul_nonneg (hβ₀ _) (sq_nonneg _)) hi').symm
  apply lintegral_congr
  intro k
  -- For each k separately, translate by a central point at height H(ky).
  refine (shift_inner μM e hl hφ hs (k.val * y) (hK.heightCoordinates e (k.val * y)) β).symm.trans ?_
  apply lintegral_congr
  intro q
  dsimp only [w, inverseModulus, normWeight]
  rw [mul_assoc (map F P G p _) k.val y, hK.heightCoordinates_map_mul, mul_left_comm]

/-- A zero integral forces the continuous weighted square to vanish on the
whole quotient. A central translate places any given point over a nonzero weight. -/
private theorem section_eq_zero (hl : IsRationalLeviSubgroup l)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hβ : Continuous β) (hβ₀ : ∀ z, 0 ≤ β z) (hβ₁ : (∫ z, β z) = 1)
    {φ : Gₐ → ℂ} (hc : Continuous φ)
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    (hs : IsSplitComponentEquivariant p l φ)
    (hzero : (∫⁻ q : LeftCosetSpace (principalParabolic p),
      ENNReal.ofReal (β (hK.heightCoordinates e q.out) * ‖φ q.out‖ ^ 2)
        ∂principalParabolicMeasure p) = 0) : φ = 0 := by
  let w := fun g => β (hK.heightCoordinates e g) * ‖φ g‖ ^ 2
  have hw : Continuous w := (hβ.comp (hK.continuous_heightCoordinates e)).mul (hc.norm.pow 2)
  have hp : ∀ d ∈ principalParabolic p, ∀ g, w (d * g) = w g := by
    intro d hd g
    have hd' := mem_parabolicQuotientSubgroup_of_rational_range (p := p) iU l hU hd.1 hd.2
    simp only [w, IsIwasawaCompact.heightCoordinates,
      hK.height_leftInvariant_parabolic iU l hU.1.isUnipotent d hd', hφ d hd']
  let : BorelSpace (LeftCosetSpace (principalParabolic p)) :=
    discreteQuotientBorelSpace _ (principalParabolic_discrete p)
  let : (principalParabolicMeasure p).IsOpenPosMeasure :=
    isOpenPosMeasure_discreteQuotientMeasure _ (principalParabolic_discrete p) Measure.haar
  have hq := continuous_out (principalParabolic p) w hw hp
  have ha : (fun q : LeftCosetSpace (principalParabolic p) => w q.out)
      =ᵐ[principalParabolicMeasure p] 0 := by
    filter_upwards [(lintegral_eq_zero_iff hq.measurable.ennreal_ofReal).mp hzero] with q h
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (mul_nonneg (hβ₀ _) (sq_nonneg _))
  have he := (hq.ae_eq_iff_eq _ continuous_zero).mp ha
  have hw₀ (g : Gₐ) : w g = 0 := by
    rw [← out_mk_of_invariant (principalParabolic p) w hp g]
    exact congrFun he _
  obtain ⟨z, hz⟩ : ∃ z, β z ≠ 0 := by
    by_contra! h
    simp [h] at hβ₁
  funext g
  obtain ⟨b, hb, -, hbg⟩ := central_height e hl (z - hK.heightCoordinates e g)
  have ht := hw₀ (mG b * g)
  dsimp only [w] at ht
  change parameterCoordinates F P e (characterLog F P (map F M P l b)) = _ at hbg
  rw [hK.heightCoordinates_map_mul, hbg, sub_add_cancel, hs b hb] at ht
  have ht' := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp ht).resolve_left hz))
  exact (mul_eq_zero.mp ht').resolve_left (Complex.exp_ne_zero _)

end Quotient

/-- Faithfulness, isometry and norm continuity for normalized continuous sections. -/
theorem inducedSectionNorm : InducedSectionNormStatement := by
  intro F _ _ G P M U _ _ _ _ _ _ _ _ p _ iU l _ π hG _ hl hU hmul _ K hK μM _ hμ
    n e β hβ _ hβ₀ hβ₁ φ hc hφ hs μI f hmem
  have formula := norm_sq_on_quotient hK μM e hG hl hU hμ hβ hβ₀ hc hφ hs
  have hbase := formula 1
  simp only [mul_one] at hbase
  have hn (y : AdelicGroupPoints F G) : eLpNorm (f y) 2 μI =
      eLpNorm (inducedRestriction K p l φ) 2 μI :=
    (ENNReal.pow_right_strictMono (n := 2) two_ne_zero).injective ((formula y).trans hbase.symm)
  refine ⟨?_, hn, ?_⟩
  · intro hz
    apply section_eq_zero hK e hl hU hβ hβ₀ hβ₁ hc hφ hs
    rw [← hbase, (eLpNorm_eq_zero_iff two_ne_zero).mpr hz, zero_pow two_ne_zero]
  · have hm (y : AdelicGroupPoints F G) : MemLp (f y) 2 μI := by
      rw [memLp_iff, hn]
      exact hmem.eLpNorm_lt_top
    refine ⟨hm, continuous_toLp_of_constant_norm f hm ?_ (fun x y => (hn x).trans (hn y).symm)⟩
    intro z
    exact hc.comp (continuous_const.mul continuous_id)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
