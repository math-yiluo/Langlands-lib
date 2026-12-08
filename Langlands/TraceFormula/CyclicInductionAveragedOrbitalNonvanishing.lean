import Langlands.TraceFormula.AdelicOrbitalProductScalar
import Langlands.TraceFormula.CyclicInductionAverageMatching

/-! # Nonvanishing of the averaged ordinary orbital integral of a cyclic induction tensor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal ENNReal CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.JacquetLanglands Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped PlaceCompletion

universe u

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K))
set_option hygiene false in
local notation "Y" => normOneSubgroup L Hₘ
set_option hygiene false in
local notation "X" => AdelicGroupPoints L Hₘ
set_option hygiene false in
local notation "XW" => AdelicGroupPoints K Wₘ
local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m : ℕ} {S : Finset (Place K)}
  (NH : AdelicHaarFactors K Wₘ (localIntegralFamily K L m) S)
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ Hₘ)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH)

set_option hygiene false in
local notation "P" => weilAdelicComparison K L m
set_option hygiene false in
local notation "D" => normOneDecompositionMulEquiv L Hₘ TH iH hiH IH eH hcH
set_option hygiene false in
local notation "α" => normalizedPositiveHaarMeasure L Hₘ TH iH hiH IH eH hcH
set_option hygiene false in
local notation "A" => intrinsicSubgroup L TH

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
/-- Two factored upper tests share their infinite factors. If the norm-one
orbital integral of the positive average of one is nonzero, replacing its
finite factors by locally nonvanishing tests preserves nonvanishing.
The finite factors are on the completed Weil restriction groups. -/
def CyclicInductionAveragedOrbitalNonvanishingStatement : Prop :=
  ∀ [(haar : Measure Y).IsMulRightInvariant]
    (r : Y),
    let rW := (P).symm r.val
    let CWloc (i : Place K) := C[atPlace K Wₘ i rW]
    let CH := C[r]
    IsClosed (Set.range fun x : Y => twistedConj (MonoidHom.id Y) x r) →
    (∀ i, ∀ x y : CWloc i, x * y = y * x) →
    (∀ v : InfinitePlace K, (Sum.inl v : Place K) ∈ S) →
    (∀ i ∉ S, atPlace K Wₘ i rW ∈ localIntegralFamily K L m i ∧
      IsTwistedCosetCondition (MonoidHom.id _) (atPlace K Wₘ i rW)
        (localIntegralFamily K L m i : Set _)) →
    (∀ (a : A) (p : FinitePlace K),
      atPlace K Wₘ (.inr p) ((P).symm (positivePointMap L Hₘ TH iH a)) = 1) →
    ∀ (f g : C_c(X, ℂ)) (floc gloc : ∀ i, PlaceGroupPoints K Wₘ i → ℂ),
    IsAdelicFactorization K S floc (localIntegralFamily K L m) (f ∘ P) →
    IsAdelicFactorization K S gloc (localIntegralFamily K L m) (g ∘ P) →
    (∀ v : InfinitePlace K, floc (.inl v) = gloc (.inl v)) →
    (∀ (p : FinitePlace K), (Sum.inr p : Place K) ∈ S →
      ∀ (μT : Measure (CWloc (.inr p))) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
        (νp : Measure (LeftQuotient (CWloc (.inr p)))),
      IsCompatible (CWloc (.inr p)) (NH.localMeasure (.inr p)) μT νp →
        orbitalIntegral (atPlace K Wₘ (.inr p) rW) νp (floc (.inr p)) ≠ 0) →
    ∀ (μC : Measure CH) [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient CH)), IsCompatible CH haar μC ν →
    let orb (h : X → ℂ) := orbitalIntegral r ν
      (fun x => ∫ a, h (positivePointMap L Hₘ TH iH a * x.val) ∂α)
    orb g ≠ 0 → orb f ≠ 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Split the full orbital integral after positive translation. The
products of finite orbital integrals are independent of the translation,
so Fubini gives the same relation for the averaged orbital integrals. -/
theorem cyclicInductionAveragedOrbitalNonvanishing :
    CyclicInductionAveragedOrbitalNonvanishingStatement NH TH iH hiH IH eH hcH := by
  intro _ r rW _ CH hclosed hcomm hS htail hpos f g floc gloc hf hg hInf hFin μC _ _ _ ν hν orb hbase
  classical
  let : IsTopologicalGroup A := positiveIsTopologicalGroup L TH IH eH
  let : LocallyCompactSpace A := positiveLocallyCompactSpace L TH IH eH
  let : SecondCountableTopology A := positiveSecondCountableTopology L TH IH eH
  have : (α).IsHaarMeasure := normalizedPositiveHaarMeasure_isHaarMeasure L Hₘ TH iH hiH IH eH hcH
  have : IsFiniteMeasureOnCompacts (α) := inferInstance
  have : SigmaFinite α := normalizedPositiveHaarMeasure_sigmaFinite L Hₘ TH iH hiH IH eH hcH
  have : (α).IsMulRightInvariant :=
    normalizedPositiveHaarMeasure_isMulRightInvariant L Hₘ TH iH hiH IH eH hcH
  have : (haar : Measure X).IsMulRightInvariant :=
    ambientHaar_isMulRightInvariant L Hₘ TH iH hiH IH eH hcH
  have : (haar : Measure XW).IsMulRightInvariant := inductionWeilHaar_isMulRightInvariant
  have hC := isClosed_twistedCentralizer (MonoidHom.id Y) continuous_id r
  let : SigmaCompactSpace CH := hC.sigmaCompactSpace
  let : SigmaFinite μC := SigmaFinite.of_isFiniteMeasureOnCompacts μC
  let : LocallyCompactSpace (LeftQuotient CH) := leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient CH) := (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  have : ν.Regular := hν.regular
  have hrD := (normOneDecompositionMulEquiv_one_left TH IH eH iH hiH hcH r).symm
  let MF := fullFactorCentralizerMeasure D _ _ (fullFactor_id_comm D) r r.val hrD α μC
  let νF := ν.map (fullFactorOrbitQuotient D _ _ (fullFactor_id_comm D) r r.val hrD)
  have hF := isCompatible_fullFactor D _ _ (fullFactor_id_comm D) r r.val hrD hC α haar μC ν hν
  change IsCompatible C[r.val] (Measure.map (normOneDecomposition L Hₘ TH iH hiH IH eH)
    ((α).prod haar)) MF νF at hF
  rw [map_normalizedPositiveHaarMeasure_prod L Hₘ TH iH hiH IH eH hcH] at hF
  let E := WeightedOrbitalEquiv.centralizerEquiv (P).symm r.val
  let Q := WeightedOrbitalEquiv.quotientEquiv (P).symm r.val
  let MW := MF.map E
  let νW := νF.map Q
  let μW := (haar : Measure X).map (P).symm
  have : μW.IsHaarMeasure := (P).symm.isHaarMeasure_map _
  have : MW.IsMulRightInvariant := isMulRightInvariant_map E MF
  have : IsFiniteMeasureOnCompacts MW := IsFiniteMeasureOnCompacts.map MF E.toHomeomorph
  have : MW.IsOpenPosMeasure := E.continuous.isOpenPosMeasure_map E.surjective
  have hW : IsCompatible C[rW] μW MW νW :=
    WeightedOrbitalEquiv.isCompatible_map (P).symm r.val haar MF νF hF
  let s := haarScalarFactor μW (haar : Measure XW)
  have hs : 0 < s := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hsμ : μW = s • (haar : Measure XW) := isMulLeftInvariant_eq_smul _ _
  let d := S.equivFin.symm
  obtain ⟨μi, hHi, hRi, νi, c, hνi, hc, hOrb⟩ :=
    adelicOrbitalProductScalar NH d rW hcomm htail μW s hs hsμ MW νW hW
  let _ := hHi
  let _ := hRi
  let localOrb (k : Fin S.card) (h : ∀ i, PlaceGroupPoints K Wₘ i → ℂ) :=
    orbitalIntegral (atPlace K Wₘ (d k) rW) (νi k) (h (d k))
  let finite (k : Fin S.card) : Prop := ∃ p : FinitePlace K, ((d k).val : Place K) = .inr p
  let fac (h : ∀ i, PlaceGroupPoints K Wₘ i → ℂ) := ∏ k ∈ Finset.univ.filter finite, localOrb k h
  have hfac : fac floc ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hk).2
    have hpS : (Sum.inr p : Place K) ∈ S := hp ▸ (d k).property
    have key (i : Place K) (hi : i = (d k).val) :
        ∀ (μT : Measure C[atPlace K Wₘ i rW]) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
          (νp : Measure (LeftQuotient C[atPlace K Wₘ i rW])),
        IsCompatible C[atPlace K Wₘ i rW] (NH.localMeasure i) μT νp →
          orbitalIntegral (atPlace K Wₘ i rW) νp (floc i) ≠ 0 := by
      rw [hp] at hi
      subst i
      exact hFin p hpS
    exact key _ rfl (μi k) (νi k) (hνi k)
  let posW (a : A) := (P).symm (positivePointMap L Hₘ TH iH a)
  let shift (a : A) (h : ∀ i, PlaceGroupPoints K Wₘ i → ℂ)
      (i : Place K) (x : PlaceGroupPoints K Wₘ i) := h i (atPlace K Wₘ i (posW a) * x)
  have hshift (a : A) (h : X → ℂ) (hloc : ∀ i, PlaceGroupPoints K Wₘ i → ℂ)
      (hh : IsAdelicFactorization K S hloc (localIntegralFamily K L m) (h ∘ P)) :
      IsAdelicFactorization K S (shift a hloc) (localIntegralFamily K L m)
        (fun z => h (positivePointMap L Hₘ TH iH a * P z)) := by
    have key := IsAdelicFactorization.mul_left K S _ (a := posW a) hh
      (ψloc := shift a hloc) (fun i hi => by
        cases i with
        | inl v => exact (hi (hS v)).elim
        | inr p => exact hpos a p) (fun _ _ _ => rfl)
    simpa only [Function.comp_apply, map_mul, posW, ContinuousMulEquiv.apply_symm_apply] using key
  have hpt (a : A) (h : X → ℂ) :
      orbitalIntegral rW νW (fun z => h (positivePointMap L Hₘ TH iH a * P z)) =
        orbitalIntegral r ν (fun x => h (D (a, x))) := by
    let h' := fun x => h (positivePointMap L Hₘ TH iH a * x)
    change orbitalIntegral rW νW (h' ∘ P) = _
    change orbitalIntegral ((P).symm r.val) (νF.map Q) (h' ∘ P) = _
    rw [orbitalIntegral_map_quotientEquiv (P).symm]
    have hcomp : (h' ∘ P) ∘ (P).symm = h' := by
      funext y
      simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
    rw [hcomp]
    have horb : orbitalIntegral r.val νF h' = orbitalIntegral r ν (fun x => h' (D (1, x))) :=
      twistedOrbitalIntegral_fullFactor D _ _ (fullFactor_id_comm D) r r.val hrD ν h'
    rw [horb]
    simp only [h', orbitalIntegral, normOneDecompositionMulEquiv_apply, map_one, one_mul]
  have hfac_shift (a : A) (h : ∀ i, PlaceGroupPoints K Wₘ i → ℂ) : fac (shift a h) = fac h := by
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hk).2
    have hz : atPlace K Wₘ (d k) (posW a) = 1 := by rw [hp]; exact hpos a p
    simp only [localOrb, shift, hz, one_mul]
  have hArch (a : A) :
      (∏ k ∈ Finset.univ.filter (fun k => ¬ finite k), localOrb k (shift a floc)) =
        ∏ k ∈ Finset.univ.filter (fun k => ¬ finite k), localOrb k (shift a gloc) := by
    apply Finset.prod_congr rfl
    intro k hk
    have hn := (Finset.mem_filter.mp hk).2
    cases hdk : (d k).val with
    | inr p => exact (hn ⟨p, hdk⟩).elim
    | inl v =>
      have he : floc (d k) = gloc (d k) := hdk.symm ▸ hInf v
      simp only [localOrb, shift, he]
  have hprod (a : A) :
      fac gloc * orbitalIntegral r ν (fun x => f (D (a, x))) =
        fac floc * orbitalIntegral r ν (fun x => g (D (a, x))) := by
    rw [← hpt a, ← hpt a, hOrb (shift a floc) _ (hshift a f floc hf),
      hOrb (shift a gloc) _ (hshift a g gloc hg)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ finite,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ finite]
    change fac gloc * ((c : ℂ) * (fac (shift a floc) * _)) =
      fac floc * ((c : ℂ) * (fac (shift a gloc) * _))
    rw [hfac_shift, hfac_shift, hArch]
    ac_rfl
  have havg (h : C_c(X, ℂ)) :
      orb h = ∫ a, orbitalIntegral r ν (fun x => h (D (a, x))) ∂α := by
    change twistedOrbitalIntegral (MonoidHom.id Y) r ν (fun x => ∫ a, h (D (a, x)) ∂α) = _
    exact twistedOrbitalIntegral_average_fullFactor D _ r continuous_id hclosed α ν h
      h.continuous h.hasCompactSupport
  have hEq : fac gloc * orb f = fac floc * orb g := by
    rw [havg f, havg g, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hprod)
  intro hz
  rw [hz, mul_zero] at hEq
  exact mul_ne_zero hfac hbase hEq.symm

end Langlands.TraceFormula
