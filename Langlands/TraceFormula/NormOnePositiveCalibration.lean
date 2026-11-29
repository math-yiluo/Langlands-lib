import Langlands.TraceFormula.GlobalizationQuotientConvolution
import Langlands.TraceFormula.NormOneFinitePlaceGeometricTerm

/-! # Nonvanishing of a norm-one trace from a finite-place orbital integral -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.BaseChange AdelicGroupAutomorphism

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

set_option maxHeartbeats 1500000
set_option maxRecDepth 4300

private theorem orbitalIntegral_re_pos {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (θ : H →* H) (hθ : Continuous θ) (r : H)
    (ν : Measure (LeftQuotient (twistedCentralizer θ r))) [ν.IsOpenPosMeasure]
    (f : H → ℂ) (hf : Continuous f)
    (hInt : Integrable (twistedOrbitFunction θ r f) ν) (hNonneg : ∀ x, 0 ≤ (f x).re)
    (x : H) (hPos : 0 < (f (twistedConj θ x r)).re) :
    0 < (twistedOrbitalIntegral θ r ν f).re := by
  let C := twistedCentralizer θ r
  have hContinuous : Continuous (twistedOrbitFunction θ r f) := by
    rw [(leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff]
    exact hf.comp ((continuous_inv.mul continuous_const).mul hθ)
  have hNonneg' (q : LeftQuotient C) : 0 ≤ (twistedOrbitFunction θ r f q).re := by
    induction q using Quotient.inductionOn with
    | h y => exact hNonneg _
  calc
    0 < ∫ q, (twistedOrbitFunction θ r f q).re ∂ν :=
      integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp hContinuous)
        hInt.re hNonneg' (x := Quotient.mk _ x) hPos.ne'
    _ = (twistedOrbitalIntegral θ r ν f).re := integral_re hInt

section Adelic

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i)

local notation "A" => AdelicGroupPoints K G
local notation "H" => normOneSubgroup K G
local notation "ρ" => normalizedPositiveHaarMeasure K G T i hi I e hc
local notation "P" => positivePointMap K G T i

private theorem positiveSlice_integrable (f : C_c(A, ℂ)) (y : H) :
    Integrable (fun t => f (P t * (y : A))) ρ := by
  let j : intrinsicSubgroup K T → intrinsicSubgroup K T × H := fun t => (t, y)
  have hj : IsClosedEmbedding j := ⟨isEmbedding_prodMkLeft y, by
    have hRange : Set.range j = Prod.snd ⁻¹' {y} := by
      ext z
      simp [j, Prod.ext_iff, eq_comm]
    rw [hRange]
    exact isClosed_singleton.preimage continuous_snd⟩
  have hComp := (normOneDecomposition K G T i hi I e).isClosedEmbedding.comp hj
  have hEq : normOneDecomposition K G T i hi I e ∘ j = fun t => P t * (y : A) := by
    funext t
    exact normOneDecomposition_apply K G T i hi I e (t, y)
  have hSlice : IsClosedEmbedding (fun t => P t * (y : A)) := hEq ▸ hComp
  let : (ρ).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure K G T i hi I e hc
  exact (f.continuous.comp hSlice.continuous).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_isClosedEmbedding hSlice)

variable (v : FinitePlace K)

local notation "M" => PlaceGroupPoints K G (Sum.inr v)
local notation "J" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (normOneFinitePlaceProjection K G v))
local notation "D" => normOneFinitePlaceDecomposition K G v T i hi I e hc
local notation "s" => finitePlacePointInclusion K G v

omit [LocallyOfFiniteType G.X.hom] in
private theorem exterior_at_normOneDecomposition
    (fw : A → ℂ) (hfw : ∀ z x, fw (z * s x) = fw z)
    (m : M) (z : J) (t : intrinsicSubgroup K T) :
    fw (P t * (D (m, z) : A)) =
      fw (P (t * (positiveFactor K G T i hi I e (s m))⁻¹) * (z.val : A)) := by
  let b := positiveFactor K G T i hi I e (s m)
  have hD : (D (m, z) : A) = ((P b)⁻¹ * s m) * (z.val : A) := by
    change (normOneFactor K G T i hi I e (s m) : A) * (z.val : A) = _
    rw [normOneFactor_val]
  have hComm : Commute (s m) (z.val : A) := by
    apply ext_atPlace K G
    intro j
    rw [map_mul, map_mul]
    by_cases h : j = .inr v
    · subst j
      have hz : atPlace K G (.inr v) (z.val : A) = 1 := z.property
      rw [hz, mul_one, one_mul]
    · rw [atPlace_finitePlacePointInclusion_of_ne K G v j h, one_mul, mul_one]
  have hTransport : P t * (D (m, z) : A) = P (t * b⁻¹) * (z.val : A) * s m := by
    rw [hD, map_mul, map_inv]
    simp only [mul_assoc, hComm.eq]
  exact (congrArg fw hTransport).trans (hfw _ m)

/-- With a nonzero finite-place orbital integral and a nonnegative exterior,
one positive exterior value ensures nonvanishing of the isolated trace. -/
def NormOnePositiveCalibrationStatement : Prop :=
  let μH : Measure H := Measure.haar
  let R := rationalNormOneSubgroup K G
  ∀ [MeasurableSpace M] [BorelSpace M] [μH.IsMulRightInvariant]
    (a : Aut G), i ≫ a.asIso.hom = i →
    ∀ (r : R),
    let θ := (normOneAut K a).toMonoidHom
    let θv := G.affinePointsTarget a.asIso.hom (placeCompletion K (.inr v))
    let γ := ((D).symm (r : H)).1
    let Cv := twistedCentralizer θv γ
    (∀ x y : twistedCentralizer θ (r : H), x * y = y * x) →
    ∀ (μv : Measure M) [μv.IsHaarMeasure]
      (μCv : Measure Cv) [μCv.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μCv]
      [μCv.IsOpenPosMeasure] (νv : Measure (LeftQuotient Cv)),
    IsCompatible Cv μv μCv νv →
    ∀ (fv : M → ℂ) (fw : A → ℂ),
    (∀ z x, fw (z * s x) = fw z) →
    let tensor (f : M → ℂ) := fun z : A => f (atPlace K G (.inr v) z) * fw z
    Continuous fv → Continuous (tensor fv) → HasCompactSupport (tensor fv) →
    (∀ z, 0 ≤ (fw z).re) →
    (∃ t : intrinsicSubgroup K T, 0 < (fw (P t * ((r : H) : A))).re) →
    twistedOrbitalIntegral θv γ νv fv ≠ 0 →
    let fvPos : M → ℂ := fun m => Complex.ofReal (Complex.normSq (fv m))
    let hpos : H → ℂ := normOnePositiveAverage K G T i ρ (tensor fvPos)
    (∀ d : TwistedGeometricMeasures R θ (r : H) μH,
      d.rational Set.univ ≠ ⊤ ∧ Integrable (twistedOrbitFunction θ (r : H) hpos) d.orbital) →
    ∀ t : ℂ,
    (∀ d : TwistedGeometricMeasures R θ (r : H) μH,
      t = d.term (normOnePositiveAverage K G T i ρ (tensor fv))) →
    t ≠ 0

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem normOnePositiveCalibration : NormOnePositiveCalibrationStatement K G T i hi I e hc v :=
  by
  unfold NormOnePositiveCalibrationStatement
  intro μH R _ _ _ a ha r θ θv γ Cv hComm μv _ μCv _ _ _ νv hνv fv fw hfw tensor
    hfv hF hSupp hNonneg hExtPos hLoc fvPos hpos hInt t hTrace
  have hProd : tensor fvPos = fun z => star (fv (atPlace K G (.inr v) z)) * tensor fv z := by
    funext z
    simp only [tensor, fvPos, ← mul_assoc, Complex.star_def, Complex.conj_mul',
      Complex.sq_norm, ← Complex.ofReal_pow]
  let F : C_c(A, ℂ) :=
    ⟨⟨tensor fvPos, by
      rw [hProd]
      exact (continuous_star.comp (hfv.comp (atPlace K G (.inr v)).continuous)).mul hF⟩,
      by
        change HasCompactSupport (tensor fvPos)
        rw [hProd]
        exact hSupp.mul_left⟩
  have hFRe (z : A) : (F z).re = ‖fv (atPlace K G (.inr v) z)‖ ^ 2 * (fw z).re := by
    change (Complex.ofReal (Complex.normSq (fv (atPlace K G (.inr v) z))) * fw z).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sq_norm]
  have hFNonneg (z : A) : 0 ≤ (F z).re := by
    rw [hFRe]
    exact mul_nonneg (sq_nonneg _) (hNonneg z)
  have hLocPoint : ∃ x : M, fv (twistedConj θv x γ) ≠ 0 := by
    by_contra! h
    apply hLoc
    unfold twistedOrbitalIntegral
    have hz : twistedOrbitFunction θv γ fv = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact h x
    simp only [hz, Pi.zero_apply, integral_zero]
  obtain ⟨x, hx⟩ := hLocPoint
  obtain ⟨b, hb⟩ := hExtPos
  let j := ((D).symm (r : H)).2
  let m := twistedConj θv x γ
  let y : H := D (x, 1)
  let z : H := twistedConj θ y (r : H)
  have hy : z = D (m, j) := by
    have hSplit := normOneFinitePlaceDecomposition_twist K G v T i hi I e hc a ha (x, 1)
    change (D (x, 1))⁻¹ * (r : H) * normOneAut K a (D (x, 1)) = D (m, j)
    rw [hSplit, map_one, ← map_inv, ← (D).apply_symm_apply (r : H), ← map_mul, ← map_mul]
    congr 1
    exact Prod.ext rfl (by simp [j])
  let c₀ := positiveFactor K G T i hi I e (s γ)
  let c₁ := positiveFactor K G T i hi I e (s m)
  let b' := b * c₀⁻¹ * c₁
  have hb' : fw (P b' * z.val) = fw (P b * ((r : H) : A)) := by
    rw [hy, exterior_at_normOneDecomposition K G T i hi I e hc v fw hfw]
    have he := exterior_at_normOneDecomposition K G T i hi I e hc v fw hfw γ j b
    rw [show D (γ, j) = (r : H) from (D).apply_symm_apply _] at he
    simpa only [b', c₁, mul_inv_cancel_right, c₀] using he.symm
  have hLocalAt : atPlace K G (.inr v) (P b' * z.val) = m := by
    have hT : IsSplitTorus T.toGrp := ⟨I, inferInstance, ⟨e⟩⟩
    rw [atPlace_positivePointMap_mul K G T i hT v, hy]
    exact (normOneFinitePlaceDecomposition_symm_fst K G v T i hi I e hc (D (m, j))).symm.trans
      (congrArg Prod.fst ((D).symm_apply_apply (m, j)))
  have hFPos : 0 < (F (P b' * z.val)).re := by
    rw [hFRe, hb', hLocalAt]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hx) 2) hb
  obtain ⟨νj, d, _, _, _, hFactor⟩ :=
    normOneFinitePlaceGeometricTerm K G v T i hi I e hc a ha r hComm μv μCv νv hνv
  have hAv (z : H) : hpos z = globalizationNormOneAverage K G T i hi I e hc F z := rfl
  have hAvCont : Continuous hpos :=
    (show hpos = _ from funext hAv).symm ▸
      (globalizationNormOneAverage K G T i hi I e hc F).continuous
  have hAvRe (z : H) : (hpos z).re = ∫ b, (F (P b * (z : A))).re ∂ρ :=
    (integral_re (positiveSlice_integrable K G T i hi I e hc F z)).symm
  have hAvNonneg (z : H) : 0 ≤ (hpos z).re := by
    rw [hAvRe]
    exact integral_nonneg (fun b => hFNonneg _)
  let : (ρ).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure K G T i hi I e hc
  have hAvPos : 0 < (hpos z).re := by
    rw [hAvRe]
    exact integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp (F.continuous.comp ((P).continuous.mul continuous_const)))
      (positiveSlice_integrable K G T i hi I e hc F z).re (fun b => hFNonneg _) (x := b') hFPos.ne'
  let := d.rightInvariant
  let : d.orbital.IsOpenPosMeasure := d.orbital_compatible.isOpenPosMeasure
  have hOrb := orbitalIntegral_re_pos θ (normOneAut K a).continuous (r : H) d.orbital hpos
    hAvCont (hInt d).2 hAvNonneg y hAvPos
  have hFactorPos := (hFactor fw hfw fvPos).1
  change twistedOrbitalIntegral θ (r : H) d.orbital hpos = _ at hFactorPos
  have hExterior : twistedOrbitalIntegral (normOneFinitePlaceKernelTwist K G v a).toMonoidHom j νj
      (fun z : J => normOnePositiveAverage K G T i ρ fw z.val) ≠ 0 := by
    intro hZero
    rw [hZero, mul_zero] at hFactorPos
    rw [hFactorPos, Complex.zero_re] at hOrb
    exact lt_irrefl 0 hOrb
  have hVol : ((d.rational Set.univ).toReal : ℂ) ≠ 0 := d.covolume_ne_zero (hInt d).1
  rw [hTrace d]
  exact ((hFactor fw hfw fv).2).symm ▸ mul_ne_zero (mul_ne_zero hVol hExterior) hLoc

end Adelic

end Langlands.TraceFormula
