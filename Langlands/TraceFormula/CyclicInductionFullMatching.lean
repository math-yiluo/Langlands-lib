import Langlands.TraceFormula.CyclicInductionLocalMatching
import Langlands.TraceFormula.CyclicInductionGlobalCentralizer
import Langlands.TraceFormula.AdelicCharacterSplit
import Langlands.TraceFormula.GeneralLinearBaseChangeHaarData
import Langlands.TraceFormula.GeneralLinearBaseChangeUnitMatching
import Langlands.TraceFormula.GeneralLinearInductionGlobalMatchingStatement

/-!
# Matching of full adelic orbital integrals for cyclic automorphic induction

Let `r` be a rational point of the Weil restriction `Res_{L/K} GL_m (𝔸_K)` and `q` the rational point
of `GL_{ml}(𝔸_K)` given by `ι_b(r')`, `ι_b(r')` regular semisimple, with an isomorphism `E` of their
centralizers that is the local embedding `ι_i` at every place. Given a finite set `T ⊇ S` of places
outside which both points are integral and satisfy the integral coset conditions, `E` respects
the integral subgroups and `ω` is trivial on the integral points of `GL_{ml}(𝔸_K)^T`, and given
transfer factors whose product over `T` at `r'` is `1`, matching local functions at the places of
`T` give matching full orbital integrals: the orbital integral of `f` at `r` and the
`ω`-weighted orbital integral of `φ` at `q` agree up to the ratio of the Haar normalizations and the
ratio `s` of the centralizer measures (`inductionFullOrbitalIntegral_matching`).
See `CyclicInductionFullMatching.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GeneralLinearGroup Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map
  subgroupSecondCountable' subgroupBorelSpace'

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₘ" => weilGroup K L GLₘ
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L) {m : ℕ}
  {S : Finset (Place K)}

/-- The local character `ω_i` of `GL_{ml}(K_i)` attached to a character `ω` of `GL_{ml}(𝔸_K)`. -/
abbrev localCharacter (ω : AdelicGroupPoints K Gₘₗ →* Circle) (i : Place K) :
    GL (Fin (m * l)) (placeCompletion K i) →* Circle :=
  ω.comp ((ofPlace K Gₘₗ i).comp (localGLEquiv K (m * l) i).symm.toMonoidHom)

theorem isRegularSemisimple_map_restrictionEmbedding (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) (i : Place K) :
    IsRegularSemisimple (Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i))
      (restrictionEmbedding b m r')) := by
  unfold IsRegularSemisimple at hr ⊢
  change ((restrictionEmbedding b m r' : Matrix (Fin (m * l)) (Fin (m * l)) K).map
    (algebraMap K (placeCompletion K i))).charpoly.Separable
  rw [Matrix.charpoly_map]
  exact hr.map

set_option maxHeartbeats 1000000 in
/-- The local centralizer of `r'_i` read in `GL_m(E_i)` is commutative, at every place. -/
theorem placeCentralizer_mul_comm_weil (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r')) (r : AdelicGroupPoints K Wₘ)
    (hr_loc : ∀ i, localPointsHomeomorph K L m i (atPlace K Wₘ i r) = localRational K L m i r')
    (i : Place K) (c c' : twistedCentralizer (MonoidHom.id (PlaceGroupPoints K Wₘ i))
      (atPlace K Wₘ i r)) : c * c' = c' * c := by
  have key : ∀ (g₀ : GL (Fin m) (LocalBaseChangeAlgebra K L i)) (hg₀ : g₀ = localRational K L m i r')
      (a a' : twistedCentralizer (MonoidHom.id _) g₀), a * a' = a' * a := by
    intro g₀ hg₀
    subst hg₀
    exact localRationalCentralizer_mul_comm r' hr
  let e := WeightedOrbitalEquiv.centralizerEquiv (localPointsHomeomorph K L m i) (atPlace K Wₘ i r)
  apply e.injective
  have h := key _ (hr_loc i) (e c) (e c')
  rw [← map_mul, ← map_mul] at h
  exact h

set_option hygiene false in
local notation "idW" => MonoidHom.id (AdelicGroupPoints K Wₘ)
set_option hygiene false in
local notation "idG" => MonoidHom.id (AdelicGroupPoints K Gₘₗ)
set_option hygiene false in
local notation "θW" => fun i => MonoidHom.id (PlaceGroupPoints K Wₘ i)
set_option hygiene false in
local notation "θG" => fun i => MonoidHom.id (PlaceGroupPoints K Gₘₗ i)
set_option hygiene false in
local notation "CW" => twistedCentralizer idW r
set_option hygiene false in
local notation "CG" => twistedCentralizer idG q

/-- The centralizer isomorphism in the place-point coordinates. -/
def inductionCentralizerAtPlace (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (r : AdelicGroupPoints K Wₘ) (q : AdelicGroupPoints K Gₘₗ) (i : Place K)
    (hr_loc : localPointsHomeomorph K L m i (atPlace K Wₘ i r) = localRational K L m i r')
    (hq_loc : localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i q) =
      algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r')) :
    twistedCentralizer (θW i) (atPlace K Wₘ i r) ≃ₜ*
      twistedCentralizer (θG i) (atPlace K Gₘₗ i q) :=
  centralizerTransport (localPointsHomeomorph K L m i) (localGLHomeomorph K (m * l) i)
    (atPlace K Wₘ i r) (atPlace K Gₘₗ i q) _ _ hr_loc hq_loc (localInductionCentralizerEquiv r' hr)

theorem inductionCentralizerAtPlace_apply (r' : GL (Fin m) L)
    (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (r : AdelicGroupPoints K Wₘ) (q : AdelicGroupPoints K Gₘₗ) (i : Place K)
    (hr_loc : localPointsHomeomorph K L m i (atPlace K Wₘ i r) = localRational K L m i r')
    (hq_loc : localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i q) =
      algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r'))
    (c : twistedCentralizer (θW i) (atPlace K Wₘ i r)) :
    localGLHomeomorph K (m * l) i (inductionCentralizerAtPlace b r' hr r q i hr_loc hq_loc c) =
      algebraRestrictionEmbedding (localBasis K L b i) m (localPointsHomeomorph K L m i c) := by
  have hc : localPointsHomeomorph K L m i c ∈
      twistedCentralizer (MonoidHom.id _) (localRational K L m i r') := by
    rw [← hr_loc]
    exact (WeightedOrbitalEquiv.centralizerEquiv (localPointsHomeomorph K L m i) _ c).property
  exact centralizerTransport_apply _ _ _ _ _ _ hr_loc hq_loc (localInductionCentralizerEquiv r' hr) c hc

open Classical in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Local transfer gives full adelic matching when the transfer factors have product one and the
integral factors outside the finite set satisfy the coset conditions. -/
theorem inductionFullOrbitalIntegral_matching
    [(Measure.haar : Measure (AdelicGroupPoints K Wₘ)).IsMulRightInvariant]
    [(Measure.haar : Measure (AdelicGroupPoints K Gₘₗ)).IsMulRightInvariant]
    (NH : AdelicHaarFactors K Wₘ (localIntegralFamily K L m) S)
    (NG : AdelicHaarFactors K Gₘₗ (glIntegralFamily K (m * l)) S)
    (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (r' : GL (Fin m) L) (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
    (r : AdelicGroupPoints K Wₘ) (q : AdelicGroupPoints K Gₘₗ)
    (hr_loc : ∀ i, localPointsHomeomorph K L m i (atPlace K Wₘ i r) = localRational K L m i r')
    (hq_loc : ∀ i, localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i q) =
      Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K i)) (restrictionEmbedding b m r'))
    (ω : AdelicGroupPoints K Gₘₗ →* Circle)
    (hωq : ∀ c ∈ CG, ω c = 1)
    (Δ : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (T : Finset (Place K)) (hST : S ⊆ T) (hΔ : ∏ i ∈ T, Δ i (localRational K L m i r') = 1)
    (htail : ∀ i ∉ T,
      (atPlace K Wₘ i r ∈ localIntegralFamily K L m i ∧
        IsTwistedCosetCondition (θW i) (atPlace K Wₘ i r) (localIntegralFamily K L m i : Set _)) ∧
      (atPlace K Gₘₗ i q ∈ glIntegralFamily K (m * l) i ∧
        IsTwistedCosetCondition (θG i) (atPlace K Gₘₗ i q) (glIntegralFamily K (m * l) i : Set _)))
    (E : CW ≃ₜ* CG)
    (hE : ∀ i (c : CW), localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i (E c)) =
      algebraRestrictionEmbedding (localBasis K L b i) m
        (localPointsHomeomorph K L m i (atPlace K Wₘ i c)))
    (hEunit : ∀ i ∉ T, ∀ c : CW, atPlace K Gₘₗ i (E c) ∈ glIntegralFamily K (m * l) i ↔
      atPlace K Wₘ i c ∈ localIntegralFamily K L m i)
    (hωU : ∀ u ∈ awayUnitSubgroup (T := T) (glIntegralFamily K (m * l)),
      ω (u : AdelicGroupPoints K Gₘₗ) = 1)
    (M : Measure CW) [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (M' : Measure CG) [M'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M'] [M'.IsOpenPosMeasure]
    (s : ℝ≥0) (hM : Measure.map E M = s • M')
    (ν : Measure (LeftQuotient CW)) (hν : IsCompatible CW Measure.haar M ν)
    (ν' : Measure (LeftQuotient CG)) (hν' : IsCompatible CG Measure.haar M' ν')
    (f : AdelicGroupPoints K Wₘ → ℂ) (φ : AdelicGroupPoints K Gₘₗ → ℂ)
    (fS : ∀ i, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)
    (φS : ∀ i, GeneralLinear (m * l) (placeCompletion K i) → ℂ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localPointsHomeomorph K L m i)
      (localIntegralFamily K L m) f)
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localGLHomeomorph K (m * l) i)
      (glIntegralFamily K (m * l)) φ) :
    let fT (i : Place K) : GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ :=
      if i ∈ S then fS i else match i with
      | .inl _ => 0
      | .inr v => weilUnitTest K L m v
    let φT (i : Place K) : GeneralLinear (m * l) (placeCompletion K i) → ℂ :=
      if i ∈ S then φS i else match i with
      | .inl _ => 0
      | .inr v => glUnitTest K (m * l) v
    (∀ i ∈ T, AreWeightedTransferMatching (algebraRestrictionEmbedding (localBasis K L b i) m)
      (localCharacter ω i) (Δ i) (NG.coordinateMeasure (localGLHomeomorph K (m * l) i))
      (NH.coordinateMeasure (localPointsHomeomorph K L m i)) (φT i) (fT i)) →
    ((s * NG.scalar : ℝ≥0) : ℂ) * orbitalIntegral r ν f =
      (NH.scalar : ℂ) * weightedOrbitalIntegral ω q hωq ν' φ := by
  classical
  intro fT φT hmatch
  let d := T.equivFin.symm
  let DW := finiteSetDecompositionFin K Wₘ T d
  let DG := finiteSetDecompositionFin K Gₘₗ T d
  let JW := awayKernelTwist (T := T) idW θW (fun _ _ => rfl)
  let JG := awayKernelTwist (T := T) idG θG (fun _ _ => rfl)
  let rJ := (DW.symm r).2
  let qJ := (DG.symm q).2
  let UW := awayUnitOpenSubgroup (T := T) (localIntegralFamily K L m) (NH.away_unit_open T)
  let UG := awayUnitOpenSubgroup (T := T) (glIntegralFamily K (m * l)) (NG.away_unit_open T)
  let hDW := twist_finiteSetDecompositionFin (e := d) idW θW (fun _ _ => rfl)
  let hDG := twist_finiteSetDecompositionFin (e := d) idG θG (fun _ _ => rfl)
  have hJc : Continuous JW := continuous_id
  have hJc' : Continuous JG := continuous_id
  have hUW : IsCompact (UW : Set (awayKernel K Wₘ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NH.uniformlyIntegral
      (fun i hi => NH.unit_compact i (fun hs => hi (hST hs)))
  have hUG : IsCompact (UG : Set (awayKernel K Gₘₗ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NG.uniformlyIntegral
      (fun i hi => NG.unit_compact i (fun hs => hi (hST hs)))
  have hrJ : rJ ∈ UW := fun i hi => by
    change atPlace K Wₘ i (rJ : AdelicGroupPoints K Wₘ) ∈ localIntegralFamily K L m i
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K Wₘ T d r hi]
    exact (htail i hi).1.1
  have hqJ : qJ ∈ UG := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K Gₘₗ T d q hi]
    exact (htail i hi).2.1
  have hcJW : IsTwistedCosetCondition JW rJ (UW : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ idW θW (fun _ _ => rfl) NH.uniformlyIntegral rJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K Wₘ T d r hi]
    exact (htail i hi).1.2
  have hcJG : IsTwistedCosetCondition JG qJ (UG : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ idG θG (fun _ _ => rfl) NG.uniformlyIntegral qJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K Gₘₗ T d q hi]
    exact (htail i hi).2.2
  have hq_emb (i : Place K) :
      localGLHomeomorph K (m * l) i (atPlace K Gₘₗ i q) =
        algebraRestrictionEmbedding (localBasis K L b i) m (localRational K L m i r') :=
    (hq_loc i).trans (algebraRestrictionEmbedding_localRational K L b m i r').symm
  let e (i : Place K) := inductionCentralizerAtPlace b r' hr r q i (hr_loc i) (hq_emb i)
  have he (i : Place K) (z : twistedCentralizer (θW i) (atPlace K Wₘ i r)) :
      localGLHomeomorph K (m * l) i (e i z) =
        algebraRestrictionEmbedding (localBasis K L b i) m (localPointsHomeomorph K L m i z) :=
    inductionCentralizerAtPlace_apply b r' hr r q i (hr_loc i) (hq_emb i) z
  have hEloc (i : Place K) (c : CW) :
      ordinaryCentralizerAtPlace (G := Gₘₗ) (δ := q) i (E c) =
        e i (ordinaryCentralizerAtPlace (G := Wₘ) (δ := r) i c) := by
    let cᵢ := ordinaryCentralizerAtPlace (G := Wₘ) (δ := r) i c
    have h : atPlace K Gₘₗ i (E c).val = (e i cᵢ).val :=
      (localGLHomeomorph K (m * l) i).injective ((hE i c).trans (he i cᵢ).symm)
    exact Subtype.ext h
  have hCWL (k : Fin T.card) := (isClosed_twistedCentralizer (θW (d k)) continuous_id
    (atPlace K Wₘ (d k) r)).locallyCompactSpace
  have hCGL (k : Fin T.card) := (isClosed_twistedCentralizer (θG (d k)) continuous_id
    (atPlace K Gₘₗ (d k) q)).locallyCompactSpace
  have := (isClosed_twistedCentralizer JW hJc rJ).locallyCompactSpace
  have := (isClosed_twistedCentralizer JG hJc' qJ).locallyCompactSpace
  let mW (k : Fin T.card) : Measure (twistedCentralizer (θW (d k)) (atPlace K Wₘ (d k) r)) :=
    Measure.haar
  let mG (k : Fin T.card) := Measure.map (e (d k)) (mW k)
  let mJW : Measure (twistedCentralizer JW rJ) := Measure.haar
  let mJG : Measure (twistedCentralizer JG qJ) := Measure.haar
  have mWHaar : ∀ k, (mW k).IsHaarMeasure := fun k => inferInstanceAs (Measure.haar : Measure
    (twistedCentralizer (θW (d k)) (atPlace K Wₘ (d k) r))).IsHaarMeasure
  have mGHaar : ∀ k, (mG k).IsHaarMeasure := fun k => by
    have := mWHaar k
    exact (e (d k)).isHaarMeasure_map (mW k)
  have hcommWL := placeCentralizer_mul_comm_weil b r' hr r hr_loc
  have hcommGL (i : Place K) (a a' : twistedCentralizer (θG i) (atPlace K Gₘₗ i q)) :
      a * a' = a' * a := by
    obtain ⟨z, rfl⟩ := (e i).surjective a
    obtain ⟨z', rfl⟩ := (e i).surjective a'
    rw [← map_mul, ← map_mul, hcommWL i z z']
  have mWRight : ∀ k, (mW k).IsMulRightInvariant := fun k => by
    have := mWHaar k
    exact isMulRightInvariant_of_forall_mul_comm (mW k) (hcommWL (d k))
  have mGRight : ∀ k, (mG k).IsMulRightInvariant := fun k => by
    have := mGHaar k
    exact isMulRightInvariant_of_forall_mul_comm (mG k) (hcommGL (d k))
  have : mJW.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (twistedCentralizer JW rJ)).IsHaarMeasure
  have : mJG.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (twistedCentralizer JG qJ)).IsHaarMeasure
  have : mJW.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJW
    (splitTailCentralizer_mul_comm d idW θW (fun _ _ => rfl) r
      (centralizerAtPlace_mul_comm idW θW (fun _ _ => rfl) hcommWL))
  have : mJG.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJG
    (splitTailCentralizer_mul_comm d idG θG (fun _ _ => rfl) q
      (centralizerAtPlace_mul_comm idG θG (fun _ _ => rfl) hcommGL))
  have : (NH.tailMeasure hST).IsMulRightInvariant := NH.tail_rightInvariant hST
  have : (NG.tailMeasure hST).IsMulRightInvariant := NG.tail_rightInvariant hST
  have hex (k : Fin T.card) : ∃ B : Set (twistedCentralizer (θW (d k))
      (atPlace K Wₘ (d k) r)), IsCompact B ∧ B ∈ 𝓝 1 := exists_compact_mem_nhds _
  choose B hBc hBn using hex
  let B' (k : Fin T.card) := e (d k) '' B k
  have hB : ∀ k, MeasurableSet (B k) := fun k => (hBc k).isClosed.measurableSet
  have hB' : ∀ k, MeasurableSet (B' k) := fun k =>
    ((hBc k).image (e (d k)).continuous).isClosed.measurableSet
  have hBB' : ∀ k, mW k (B k) = mG k (B' k) := by
    intro k
    change _ = Measure.map (e (d k)) (mW k) (B' k)
    rw [Measure.map_apply (map_continuous (e (d k))).measurable (hB' k),
      show (e (d k)) ⁻¹' B' k = B k from Set.preimage_image_eq _ (e (d k)).injective]
  let boxW := splitCentralizerBox DW (fun k => θW (d k)) JW idW hDW r B (Subtype.val ⁻¹' (UW : Set _))
  let boxG := splitCentralizerBox DG (fun k => θG (d k)) JG idG hDG q B' (Subtype.val ⁻¹' (UG : Set _))
  have hpre : E ⁻¹' boxG = boxW := by
    ext c
    have hg := mem_splitCentralizerBox_atPlace' d idG θG (fun _ _ => rfl) q B' (glIntegralFamily K (m * l)) (E c)
    have hw := mem_splitCentralizerBox_atPlace' d idW θW (fun _ _ => rfl) r B (localIntegralFamily K L m) c
    change E c ∈ boxG ↔ _ at hg
    change c ∈ boxW ↔ _ at hw
    refine hg.trans ((and_congr (forall_congr' fun k => ?_)
      (forall_congr' fun i => imp_congr_right fun hi => hEunit i hi c)).trans hw.symm)
    change ordinaryCentralizerAtPlace (G := Gₘₗ) (δ := q) (d k) (E c) ∈ B' k ↔
      ordinaryCentralizerAtPlace (G := Wₘ) (δ := r) (d k) c ∈ B k
    rw [hEloc]
    change ordinaryCentralizerAtPlace (G := Wₘ) (δ := r) (d k) c ∈
      (e (d k)) ⁻¹' ((e (d k)) '' B k) ↔ _
    rw [Set.preimage_image_eq _ (e (d k)).injective]
  have hbox : M boxW = (s : ℝ≥0∞) * M' boxG := by
    have hmeas : MeasurableSet boxG :=
      measurableSet_splitCentralizerBox_awayUnit' d idG θG (fun _ _ => rfl) q B' hB' UG
    rw [← hpre, ← Measure.map_apply (map_continuous E).measurable hmeas, hM, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  have hfT := splitProductFunction_eq_of_factorization d hST hf
    (f' := fun i => fT i ∘ localPointsHomeomorph K L m i)
    (fun i hi => by rw [show fT i = fS i from ite_eq_left hi]) (fun i _ hi => by
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v =>
        rw [show fT (.inr v) = weilUnitTest K L m v from ite_eq_right hi]
        exact weilUnitTest_comp K L m v)
  have hφT := splitProductFunction_eq_of_factorization d hST hφ
    (f' := fun i => φT i ∘ localGLHomeomorph K (m * l) i)
    (fun i hi => by rw [show φT i = φS i from ite_eq_left hi]) (fun i _ hi => by
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v =>
        rw [show φT (.inr v) = glUnitTest K (m * l) v from ite_eq_right hi]
        exact glUnitTest_comp K (m * l) v)
  have hωloc (i : Place K) (z : PlaceGroupPoints K Gₘₗ i)
      (hz : z ∈ twistedCentralizer (θG i) (atPlace K Gₘₗ i q)) :
      ω (ofPlace K Gₘₗ i z) = 1 := by
    apply hωq
    rw [mem_twistedCentralizer_id_iff]
    apply ext_atPlace K Gₘₗ
    intro j
    rw [map_mul, map_mul]
    by_cases hj : j = i
    · subst j
      rw [atPlace_ofPlace_same]
      exact (mem_twistedCentralizer_id_iff _ _).mp hz
    · rw [atPlace_ofPlace_of_ne K Gₘₗ i j hj, one_mul, mul_one]
  let ψ (k : Fin T.card) (z : PlaceGroupPoints K Gₘₗ (d k)) :=
    Δ (d k) (localRational K L m (d k) r') *
      orbitWeight (ω.comp (ofPlace K Gₘₗ (d k))) (atPlace K Gₘₗ (d k) q)
        (φT (d k) ∘ localGLHomeomorph K (m * l) (d k)) z
  have hΔd : ∏ k, Δ (d k) (localRational K L m (d k) r') = 1 := by
    rw [Equiv.prod_comp d (fun i : T => Δ i (localRational K L m i r')),
      Finset.prod_coe_sort T (fun i => Δ i (localRational K L m i r'))]
    exact hΔ
  have hweighted : weightedOrbitalIntegral ω q hωq ν' φ =
      orbitalIntegral q ν' (splitProductFunction DG ψ (UG : Set _)) :=
    weightedOrbitalIntegral_eq_split d _ ω q hωq ν' _ φ hφT.symm _ hΔd hcJG hωU
      (fun k => hωloc (d k))
  have hloc (k : Fin T.card)
      (v : Measure (LeftQuotient (twistedCentralizer (θW (d k)) (atPlace K Wₘ (d k) r))))
      (v' : Measure (LeftQuotient (twistedCentralizer (θG (d k)) (atPlace K Gₘₗ (d k) q))))
      (hv : IsCompatible _ (NH.localMeasure (d k)) (mW k) v)
      (hv' : IsCompatible _ (NG.localMeasure (d k)) (mG k) v') :
      orbitalIntegral (atPlace K Wₘ (d k) r) v (fT (d k) ∘ localPointsHomeomorph K L m (d k)) =
        orbitalIntegral (atPlace K Gₘₗ (d k) q) v' (ψ k) := by
    have := mWHaar k
    have := mWRight k
    let i := d k
    let P := localPointsHomeomorph K L m i
    let Q := localGLHomeomorph K (m * l) i
    have hm := hmatch i (d k).property (localRational K L m i r') (by
      rw [algebraRestrictionEmbedding_localRational]
      exact isRegularSemisimple_map_restrictionEmbedding b r' hr i)
    have h₁ : IsCompatible _ ((NH.coordinateMeasure P).map P.symm) (mW k) v := by
      have hmap : (NH.coordinateMeasure P).map P.symm = NH.localMeasure i :=
        map_symm_map P.symm (NH.localMeasure i)
      rw [hmap]
      exact hv
    have h₂ : letI := isMulRightInvariant_map (e i) (mW k)
      IsCompatible _ ((NG.coordinateMeasure Q).map Q.symm) (mG k) v' := by
      dsimp only
      have hmap : (NG.coordinateMeasure Q).map Q.symm = NG.localMeasure i :=
        map_symm_map Q.symm (NG.localMeasure i)
      rw [hmap]
      exact hv'
    have h := orbitalIntegral_comp_eq_orbitWeight hm P Q _ _ (hr_loc i) (hq_emb i) (e i) (he i)
      (mW k) v v' h₁ h₂ (fun z hz => by
        change ω (ofPlace K Gₘₗ i ((localGLEquiv K (m * l) i).symm (Q z))) = 1
        rw [show (localGLEquiv K (m * l) i).symm (Q z) = z from Q.symm_apply_apply z]
        exact hωloc i z hz)
    have hχ : (localCharacter ω i).comp (Q : PlaceGroupPoints K Gₘₗ i →*
        GeneralLinear (m * l) (placeCompletion K i)) = ω.comp (ofPlace K Gₘₗ i) := by
      apply MonoidHom.ext
      intro z
      change ω (ofPlace K Gₘₗ i ((localGLEquiv K (m * l) i).symm (Q z))) = ω (ofPlace K Gₘₗ i z)
      rw [show (localGLEquiv K (m * l) i).symm (Q z) = z from Q.symm_apply_apply z]
    rw [hχ] at h
    exact h
  rw [← hfT, hweighted]
  exact splitOrbital_matching DW (fun k => θW (d k)) (fun _ => continuous_id)
    JW hJc idW hDW r DG (fun k => θG (d k)) (fun _ => continuous_id) JG hJc' idG hDG q
    (fun k => NH.localMeasure (d k)) (fun k => NG.localMeasure (d k)) mW mG
    (hμ := fun k => NH.local_isHaar (d k)) (hμ' := fun k => NG.local_isHaar (d k))
    (hrμ := fun k => NH.local_rightInvariant (d k)) (hrμ' := fun k => NG.local_rightInvariant (d k))
    (hmC := mWHaar) (hrmC := mWRight) (hmC' := mGHaar) (hrmC' := mGRight)
    (fun k => fT (d k) ∘ localPointsHomeomorph K L m (d k)) ψ hloc
    B hB B' hB' hBB' (fun k => by
      have := mWHaar k
      exact (Measure.measure_pos_of_mem_nhds (mW k) (hBn k)).ne')
    (fun k => by
      have := mWHaar k
      exact (hBc k).measure_lt_top.ne)
    (NH.tailMeasure hST) UW hUW (fun _ hk => hk) hrJ mJW hcJW
    (NG.tailMeasure hST) UG hUG (fun _ hk => hk) hqJ mJG hcJG
    ((NH.tailMeasure_unit hST).trans (NG.tailMeasure_unit hST).symm)
    NH.scalar NG.scalar s Measure.haar (NH.ambient_eq_smul hST d) Measure.haar (NG.ambient_eq_smul hST d)
    M M' hbox ν hν ν' hν'

end Langlands.TraceFormula
