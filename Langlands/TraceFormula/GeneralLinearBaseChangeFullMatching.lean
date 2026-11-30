import Langlands.TraceFormula.GeneralLinearBaseChangeCentralizers

/-! # Matching on the full adelic groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GeneralLinearGroup Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearBaseChangeMatchingIsAffine generalLinearBaseChangeMatchingSmooth
  generalLinearBaseChangeMatchingPlaceMeasurable generalLinearBaseChangeMatchingPlaceBorel
  generalLinearBaseChangeMatchingLocalMeasurable generalLinearBaseChangeMatchingLocalBorel
attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace isMulRightInvariant_map
  subgroupSecondCountable' subgroupBorelSpace'

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

section FiniteSplit

variable {K : Type u} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left]
  {S T : Finset (Place K)} {m : ℕ} (d : Fin m ≃ T)

/-- A restricted tensor product can be evaluated after splitting at any larger finite set. -/
theorem splitProductFunction_eq_of_factorization (hST : S ⊆ T)
    {φ : AdelicGroupPoints K G → ℂ} {f f' : ∀ i, PlaceGroupPoints K G i → ℂ}
    {U : ∀ i, Subgroup (PlaceGroupPoints K G i)} (hφ : IsAdelicFactorization K S f U φ)
    (hmem : ∀ i ∈ S, f' i = f i)
    (hunit : ∀ i ∈ T, i ∉ S → f' i = (U i : Set _).indicator (fun _ => (1 : ℂ))) :
    splitProductFunction (finiteSetDecompositionFin K G T d) (fun k => f' (d k))
      (awayUnitSubgroup (T := T) U : Set _) = φ := by
  classical
  funext x
  have hprod : (∏ k, f' (d k) (atPlace K G (d k) x)) = ∏ i ∈ T, f' i (atPlace K G i x) := by
    rw [← Finset.prod_coe_sort T]
    exact Equiv.prod_comp d (fun i : T => f' i (atPlace K G i x))
  have htail : ((finiteSetDecompositionFin K G T d).symm x).2 ∈ awayUnitSubgroup U ↔
      ∀ i ∉ T, atPlace K G i x ∈ U i := by
    rw [mem_awayUnitSubgroup]
    exact forall_congr' fun i => imp_congr_right fun hi => by
      rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G T d x hi]
  let V : Set (AdelicGroupPoints K G) := {y | ∀ i ∉ S, atPlace K G i y ∈ U i}
  have hx : φ x = V.indicator (fun y => ∏ i ∈ S, f i (atPlace K G i y)) x := hφ x
  rw [splitProductFunction, hx]
  simp only [finiteSetDecompositionFin_symm_fst, hprod]
  by_cases hSx : ∀ i ∉ S, atPlace K G i x ∈ U i
  · have hTx : ∀ i ∉ T, atPlace K G i x ∈ U i := fun i hi => hSx i (fun hs => hi (hST hs))
    rw [Set.indicator_of_mem (htail.mpr hTx), mul_one,
      Set.indicator_of_mem (show x ∈ V from hSx)]
    rw [← Finset.prod_subset hST (fun i hi hs => by rw [hunit i hi hs]; exact Set.indicator_of_mem (hSx i hs) _)]
    exact Finset.prod_congr rfl fun i hi => congrFun (hmem i hi) _
  · rw [Set.indicator_of_notMem (show x ∉ V from hSx)]
    by_cases hTx : ∀ i ∉ T, atPlace K G i x ∈ U i
    · push Not at hSx
      obtain ⟨i, hi, hxi⟩ := hSx
      have hiT : i ∈ T := by by_contra hn; exact hxi (hTx i hn)
      rw [Finset.prod_eq_zero hiT (by rw [hunit i hiT hi]; exact Set.indicator_of_notMem hxi _), zero_mul]
    · rw [Set.indicator_of_notMem (fun h => hTx (htail.mp h)), mul_zero]

section Centralizers

variable (Θ : AdelicGroupPoints K G →* AdelicGroupPoints K G)
  (θ : ∀ i, PlaceGroupPoints K G i →* PlaceGroupPoints K G i)
  (hΘ : ∀ x i, atPlace K G i (Θ x) = θ i (atPlace K G i x)) (δ : AdelicGroupPoints K G)

local notation "D" => finiteSetDecompositionFin K G T d
local notation "θJ" => awayKernelTwist (T := T) Θ θ hΘ
set_option quotPrecheck false in
local notation "δJ" => ((D).symm δ).2
local notation "hsplit" => twist_finiteSetDecompositionFin (e := d) Θ θ hΘ
local notation "C" => twistedCentralizer Θ δ
local notation "CJ" => twistedCentralizer θJ δJ

set_option maxHeartbeats 1500000 in
/-- Commutativity of the full centralizer descends to the tail centralizer. -/
private theorem tailCentralizer_mul_comm (hcomm : ∀ c d : C, c * d = d * c) (a b : CJ) :
    a * b = b * a := by
  let P := twistedCentralizerProductEquiv D (piTwist fun k => θ (d k)) θJ Θ hsplit δ
  let lift : CJ →* C := P.toMonoidHom.comp
    { toFun := fun c => ⟨(1, c.val), Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, c.property⟩⟩
      map_one' := rfl
      map_mul' := fun c b => Subtype.ext (Prod.ext (one_mul _).symm rfl) }
  have hInj : Function.Injective lift := by
    intro c b h
    apply Subtype.ext
    exact congrArg (fun p => p.val.2) (P.injective h)
  apply hInj
  rw [map_mul, map_mul]
  exact hcomm _ _

set_option maxHeartbeats 1500000 in
private theorem mem_splitCentralizerBox_atPlace
    (B : ∀ k : Fin m, Set (twistedCentralizer (θ (d k)) (atPlace K G (d k) δ)))
    (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) (c : C) :
    c ∈ splitCentralizerBox D (fun k => θ (d k)) θJ Θ hsplit δ B
      (Subtype.val ⁻¹' (awayUnitSubgroup (T := T) U : Set _)) ↔
    (∀ k, centralizerAtPlace Θ θ hΘ (d k) c ∈ B k) ∧ ∀ i ∉ T, atPlace K G i c.val ∈ U i := by
  change ((∀ k, centralizerAtPlace Θ θ hΘ (d k) c ∈ B k) ∧
    ((D).symm c.val).2 ∈ awayUnitSubgroup U) ↔ _
  rw [mem_awayUnitSubgroup]
  exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G T d c.val hi]

set_option maxHeartbeats 1500000 in
private theorem measurableSet_splitCentralizerBox_awayUnit [LocallyOfFiniteType G.X.hom]
    (B : ∀ k : Fin m, Set (twistedCentralizer (θ (d k)) (atPlace K G (d k) δ)))
    (hB : ∀ k, MeasurableSet (B k)) (U : OpenSubgroup (awayKernel K G T)) :
    MeasurableSet (splitCentralizerBox D (fun k => θ (d k)) θJ Θ hsplit δ B
      (Subtype.val ⁻¹' (U : Set _))) := by
  have heq : splitCentralizerBox D (fun k => θ (d k)) θJ Θ hsplit δ B
      (Subtype.val ⁻¹' (U : Set _)) =
      (⋂ k, (fun c : C => splitCentralizerEval D (fun j => θ (d j)) θJ Θ hsplit δ c k) ⁻¹' B k) ∩
        (fun c : C => ((D).symm c.val).2) ⁻¹' (U : Set (awayKernel K G T)) := by
    ext c
    simp only [splitCentralizerBox, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    apply (hB k).preimage
    apply Continuous.measurable
    apply continuous_induced_rng.mpr
    exact (atPlace K G (d k)).continuous.comp continuous_subtype_val
  · exact U.isOpen.measurableSet.preimage (continuous_snd.comp
      ((D).symm.continuous.comp continuous_subtype_val)).measurable

end Centralizers
end FiniteSplit

section FullMatching

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)
set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {l n : ℕ} {S : Finset (Place K)}
  {r : normOneSubgroup K Wₙ} {q : normOneSubgroup K GLₙ} {y : GL (Fin n) L}
  (h : AdelicNormPairLocalData K L σ l n r.val q.val y)
  (NE : AdelicHaarFactors K Wₙ (localIntegralFamily K L n) S)
  (NF : AdelicHaarFactors K GLₙ (glIntegralFamily K n) S)

set_option hygiene false in
local notation "Θ" => (adelicAut K (unitGaloisAut K L GLₙ σ)).toMonoidHom
set_option hygiene false in
local notation "idG" => MonoidHom.id (AdelicGroupPoints K GLₙ)
set_option hygiene false in
local notation "θW" => weilPlaceTwist K L σ n
set_option hygiene false in
local notation "θG" => fun i => MonoidHom.id (PlaceGroupPoints K GLₙ i)
set_option hygiene false in
local notation "hW" => (fun g i => atPlace_weilAmbientTwist K L σ n g i)
set_option hygiene false in
local notation "hG" => (fun _ _ => rfl)
set_option hygiene false in
local notation "CW" => twistedCentralizer Θ r.val
set_option hygiene false in
local notation "CG" => twistedCentralizer idG q.val

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Full adelic matching at a rational norm pair, using compatible measures and their comparison. -/
theorem fullOrbitalIntegral_matching
    [(Measure.haar : Measure (AdelicGroupPoints K Wₙ)).IsMulRightInvariant]
    [(Measure.haar : Measure (AdelicGroupPoints K GLₙ)).IsMulRightInvariant]
    (T : Finset (Place K)) (hST : S ⊆ T) (hS : ∀ w : InfinitePlace K, Sum.inl w ∈ S)
    (htail : ∀ i ∉ T,
      (atPlace K Wₙ i r.val ∈ localIntegralFamily K L n i ∧
        IsTwistedCosetCondition (θW i) (atPlace K Wₙ i r.val) (localIntegralFamily K L n i : Set _)) ∧
      (atPlace K GLₙ i q.val ∈ glIntegralFamily K n i ∧
        IsTwistedCosetCondition (θG i) (atPlace K GLₙ i q.val) (glIntegralFamily K n i : Set _)))
    (hy : ∀ v : FinitePlace K, Sum.inr v ∉ T →
      Matrix.GeneralLinearGroup.map (upperRationalLocalMap K L (.inr v)).toRingHom y ∈
        integralSubgroup (Fin n) (localIntegers K L v))
    (E : CW ≃ₜ* CG)
    (hE : ∀ i (c : CW), ordinaryCentralizerAtPlace (G := GLₙ) (δ := q.val) i (E c) =
      h.centralizerEquiv i (weilCentralizerAtPlace i c))
    (M : Measure CW) [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (M' : Measure CG) [M'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M'] [M'.IsOpenPosMeasure]
    (s : ℝ≥0) (hM : Measure.map E M = s • M')
    (ν : Measure (LeftQuotient CW)) (hν : IsCompatible CW Measure.haar M ν)
    (ν' : Measure (LeftQuotient CG)) (hν' : IsCompatible CG Measure.haar M' ν')
    (φ : AdelicGroupPoints K Wₙ → ℂ) (f : AdelicGroupPoints K GLₙ → ℂ)
    (φS : ∀ i, GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ)
    (fS : ∀ i, GeneralLinear n (placeCompletion K i) → ℂ)
    (hφ : IsAdelicFactorization K S (fun i => φS i ∘ localPointsHomeomorph K L n i)
      (localIntegralFamily K L n) φ)
    (hf : IsAdelicFactorization K S (fun i => fS i ∘ localGLHomeomorph K n i)
      (glIntegralFamily K n) f)
    (hconc : ∀ i ∈ S, AreConcordant (localGalois K L σ i) l
      (NF.coordinateMeasure (localGLHomeomorph K n i))
      (NE.coordinateMeasure (localPointsHomeomorph K L n i)) (φS i) (fS i))
    (hunit : ∀ (v : FinitePlace K), Sum.inr v ∉ S → AreConcordant (localGalois K L σ (.inr v)) l
      (NF.coordinateMeasure (localGLHomeomorph K n (.inr v)))
      (NE.coordinateMeasure (localPointsHomeomorph K L n (.inr v)))
      (weilUnitTest K L n v) (glUnitTest K n v)) :
    ((s * NF.scalar : ℝ≥0) : ℂ) * twistedOrbitalIntegral Θ r.val ν φ =
      (NE.scalar : ℂ) * twistedOrbitalIntegral idG q.val ν' f := by
  classical
  let d := T.equivFin.symm
  let DW := finiteSetDecompositionFin K Wₙ T d
  let DG := finiteSetDecompositionFin K GLₙ T d
  let JW := awayKernelTwist (T := T) Θ θW hW
  let JG := awayKernelTwist (T := T) idG θG hG
  let rJ := (DW.symm r.val).2
  let qJ := (DG.symm q.val).2
  let UW := awayUnitOpenSubgroup (T := T) (localIntegralFamily K L n) (NE.away_unit_open T)
  let UG := awayUnitOpenSubgroup (T := T) (glIntegralFamily K n) (NF.away_unit_open T)
  let hDW := twist_finiteSetDecompositionFin (e := d) Θ θW hW
  let hDG := twist_finiteSetDecompositionFin (e := d) idG θG hG
  have hΘc : Continuous Θ := (adelicAut K (unitGaloisAut K L GLₙ σ)).continuous
  have hJc := continuous_awayKernelTwist (T := T) Θ θW hW hΘc
  have hJc' := continuous_awayKernelTwist (T := T) idG θG hG continuous_id
  have hUW : IsCompact (UW : Set (awayKernel K Wₙ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NE.uniformlyIntegral
    (fun i hi => NE.unit_compact i (fun hs => hi (hST hs)))
  have hUG : IsCompact (UG : Set (awayKernel K GLₙ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NF.uniformlyIntegral
    (fun i hi => NF.unit_compact i (fun hs => hi (hST hs)))
  have hrJ : rJ ∈ UW := fun i hi => by
    change atPlace K Wₙ i (rJ : AdelicGroupPoints K Wₙ) ∈ localIntegralFamily K L n i
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K Wₙ T d r.val hi]
    exact (htail i hi).1.1
  have hqJ : qJ ∈ UG := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K GLₙ T d q.val hi]
    exact (htail i hi).2.1
  have hJW : ∀ k ∈ UW, JW k ∈ UW := fun k hk i hi => by
    change atPlace K Wₙ i (Θ k.val) ∈ localIntegralFamily K L n i
    rw [show atPlace K Wₙ i (Θ k.val) = θW i (atPlace K Wₙ i k.val) from hW k.val i]
    exact twist_mem_localIntegralFamily K L σ n i _ (hk i hi)
  have hJG : ∀ k ∈ UG, JG k ∈ UG := fun _ hk => hk
  have hcJW : IsTwistedCosetCondition JW rJ (UW : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ Θ θW hW NE.uniformlyIntegral rJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K Wₙ T d r.val hi]
    exact (htail i hi).1.2
  have hcJG : IsTwistedCosetCondition JG qJ (UG : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ idG θG hG NF.uniformlyIntegral qJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K GLₙ T d q.val hi]
    exact (htail i hi).2.2
  have hCWL (k : Fin T.card) := (isClosed_twistedCentralizer (θW (d k))
    (continuous_weilPlaceTwist K L σ n (d k)) (atPlace K Wₙ (d k) r.val)).locallyCompactSpace
  have hCGL (k : Fin T.card) := (isClosed_twistedCentralizer (θG (d k)) continuous_id
    (atPlace K GLₙ (d k) q.val)).locallyCompactSpace
  have := (isClosed_twistedCentralizer JW hJc rJ).locallyCompactSpace
  have := (isClosed_twistedCentralizer JG hJc' qJ).locallyCompactSpace
  let mW (k : Fin T.card) : Measure (twistedCentralizer (θW (d k)) (atPlace K Wₙ (d k) r.val)) :=
    Measure.haar
  let mG (k : Fin T.card) := Measure.map (h.centralizerEquiv (d k)) (mW k)
  let mJW : Measure (twistedCentralizer JW rJ) := Measure.haar
  let mJG : Measure (twistedCentralizer JG qJ) := Measure.haar
  have mWHaar : ∀ k, (mW k).IsHaarMeasure := fun k => inferInstanceAs (Measure.haar : Measure
    (twistedCentralizer (θW (d k)) (atPlace K Wₙ (d k) r.val))).IsHaarMeasure
  have mGHaar : ∀ k, (mG k).IsHaarMeasure := fun k => by
    have := mWHaar k
    exact (h.centralizerEquiv (d k)).isHaarMeasure_map (mW k)
  have mWRight : ∀ k, (mW k).IsMulRightInvariant := fun k => by
    have := mWHaar k
    exact isMulRightInvariant_of_forall_mul_comm (mW k) (h.twistedCentralizer_mul_comm (d k))
  have mGRight : ∀ k, (mG k).IsMulRightInvariant := fun k => by
    have := mGHaar k
    exact isMulRightInvariant_of_forall_mul_comm (mG k) (h.ordinaryCentralizer_mul_comm (d k))
  have : mJW.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (twistedCentralizer JW rJ)).IsHaarMeasure
  have : mJG.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (twistedCentralizer JG qJ)).IsHaarMeasure
  have hcommW : ∀ a b : CW, a * b = b * a :=
    centralizerAtPlace_mul_comm Θ θW hW h.twistedCentralizer_mul_comm
  have hcommG : ∀ a b : CG, a * b = b * a :=
    centralizerAtPlace_mul_comm idG θG hG h.ordinaryCentralizer_mul_comm
  have : mJW.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJW
    (tailCentralizer_mul_comm d Θ θW hW r.val hcommW)
  have : mJG.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJG
    (tailCentralizer_mul_comm d idG θG hG q.val hcommG)
  have : (NE.tailMeasure hST).IsMulRightInvariant := NE.tail_rightInvariant hST
  have : (NF.tailMeasure hST).IsMulRightInvariant := NF.tail_rightInvariant hST
  -- Compare the two centralizer measures on a product of compact neighborhoods and tail units.
  have hex (k : Fin T.card) : ∃ B : Set (twistedCentralizer (θW (d k))
      (atPlace K Wₙ (d k) r.val)), IsCompact B ∧ B ∈ 𝓝 1 := exists_compact_mem_nhds _
  choose B hBc hBn using hex
  let B' (k : Fin T.card) := h.centralizerEquiv (d k) '' B k
  have hB : ∀ k, MeasurableSet (B k) := fun k => (hBc k).isClosed.measurableSet
  have hB' : ∀ k, MeasurableSet (B' k) := fun k =>
    ((hBc k).image (h.centralizerEquiv (d k)).continuous).isClosed.measurableSet
  have hBB' : ∀ k, mW k (B k) = mG k (B' k) := by
    intro k
    have hm : Measurable (h.centralizerEquiv (d k)) :=
      (h.centralizerEquiv (d k)).continuous.measurable
    change _ = Measure.map (h.centralizerEquiv (d k)) (mW k) (B' k)
    rw [Measure.map_apply hm (hB' k)]
    change mW k (B k) = mW k ((h.centralizerEquiv (d k)) ⁻¹' ((h.centralizerEquiv (d k)) '' B k))
    rw [Set.preimage_image_eq _ (h.centralizerEquiv (d k)).injective]
  let boxW := splitCentralizerBox DW (fun k => θW (d k)) JW Θ hDW r.val B (Subtype.val ⁻¹' (UW : Set _))
  let boxG := splitCentralizerBox DG (fun k => θG (d k)) JG idG hDG q.val B' (Subtype.val ⁻¹' (UG : Set _))
  have hpre : E ⁻¹' boxG = boxW := by
    ext c
    have hg := mem_splitCentralizerBox_atPlace d idG θG hG q.val B' (glIntegralFamily K n) (E c)
    have hw := mem_splitCentralizerBox_atPlace d Θ θW hW r.val B (localIntegralFamily K L n) c
    change E c ∈ boxG ↔ _ at hg
    change c ∈ boxW ↔ _ at hw
    refine hg.trans (Iff.trans ?_ hw.symm)
    refine and_congr (forall_congr' fun k => ?_) (forall_congr' fun i => imp_congr_right fun hi => ?_)
    · change ordinaryCentralizerAtPlace (G := GLₙ) (δ := q.val) (d k) (E c) ∈ B' k ↔
        weilCentralizerAtPlace (d k) c ∈ B k
      rw [hE]
      change weilCentralizerAtPlace (d k) c ∈
        (h.centralizerEquiv (d k)) ⁻¹' ((h.centralizerEquiv (d k)) '' B k) ↔ _
      rw [Set.preimage_image_eq _ (h.centralizerEquiv (d k)).injective]
    · cases i with
      | inl w => exact (hi (hST (hS w))).elim
      | inr v =>
        change (ordinaryCentralizerAtPlace (G := GLₙ) (δ := q.val) (.inr v) (E c)).val ∈
          glIntegralSubgroup K n v ↔ (weilCentralizerAtPlace (.inr v) c).val ∈ localIntegralSubgroup K L n v
        rw [hE]
        exact localCentralizerEquiv_mem_unit h v (hy v hi) _
  have hbox : M boxW = (s : ℝ≥0∞) * M' boxG := by
    have hmeas : MeasurableSet boxG := measurableSet_splitCentralizerBox_awayUnit d idG θG hG q.val B' hB' UG
    have hEm : Measurable E := E.continuous.measurable
    rw [← hpre, ← Measure.map_apply hEm hmeas, hM, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  -- The factors at the extra places are the unit tests.
  let φT (i : Place K) : GeneralLinear n (LocalBaseChangeAlgebra K L i) → ℂ :=
    if i ∈ S then φS i else match i with
    | .inl _ => 0
    | .inr v => weilUnitTest K L n v
  let fT (i : Place K) : GeneralLinear n (placeCompletion K i) → ℂ :=
    if i ∈ S then fS i else match i with
    | .inl _ => 0
    | .inr v => glUnitTest K n v
  have hφT := splitProductFunction_eq_of_factorization d hST hφ
    (f' := fun i => φT i ∘ localPointsHomeomorph K L n i)
    (fun i hi => by rw [show φT i = φS i from ite_eq_left hi]) (fun i _ hi => by
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v =>
        rw [show φT (.inr v) = weilUnitTest K L n v from ite_eq_right hi]
        exact weilUnitTest_comp K L n v)
  have hfT := splitProductFunction_eq_of_factorization d hST hf
    (f' := fun i => fT i ∘ localGLHomeomorph K n i)
    (fun i hi => by rw [show fT i = fS i from ite_eq_left hi]) (fun i _ hi => by
      cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v =>
        rw [show fT (.inr v) = glUnitTest K n v from ite_eq_right hi]
        exact glUnitTest_comp K n v)
  have hconcT (i : Place K) : AreConcordant (localGalois K L σ i) l
      (NF.coordinateMeasure (localGLHomeomorph K n i))
      (NE.coordinateMeasure (localPointsHomeomorph K L n i)) (φT i) (fT i) := by
    by_cases hi : i ∈ S
    · rw [show φT i = φS i from ite_eq_left hi, show fT i = fS i from ite_eq_left hi]
      exact hconc i hi
    · cases i with
      | inl w => exact (hi (hS w)).elim
      | inr v =>
        rw [show φT (.inr v) = weilUnitTest K L n v from ite_eq_right hi,
          show fT (.inr v) = glUnitTest K n v from ite_eq_right hi]
        exact hunit v hi
  rw [← hφT, ← hfT]
  exact splitOrbital_matching DW (fun k => θW (d k)) (fun k => continuous_weilPlaceTwist K L σ n (d k))
    JW hJc Θ hDW r.val DG (fun k => θG (d k)) (fun _ => continuous_id) JG hJc' idG hDG q.val
    (fun k => NE.localMeasure (d k)) (fun k => NF.localMeasure (d k)) mW mG
    (hμ := fun k => NE.local_isHaar (d k)) (hμ' := fun k => NF.local_isHaar (d k))
    (hrμ := fun k => NE.local_rightInvariant (d k)) (hrμ' := fun k => NF.local_rightInvariant (d k))
    (hmC := mWHaar) (hrmC := mWRight) (hmC' := mGHaar) (hrmC' := mGRight)
    (fun k => φT (d k) ∘ localPointsHomeomorph K L n (d k))
    (fun k => fT (d k) ∘ localGLHomeomorph K n (d k))
    (fun k v v' hv hv' => h.orbitalIntegral_eq (d k) NE NF _ _ (hconcT (d k)) (mW k) v v' hv hv')
    B hB B' hB' hBB' (fun k => by
      have := mWHaar k
      exact (Measure.measure_pos_of_mem_nhds (mW k) (hBn k)).ne')
    (fun k => by
      have := mWHaar k
      exact (hBc k).measure_lt_top.ne)
    (NE.tailMeasure hST) UW hUW hJW hrJ mJW hcJW (NF.tailMeasure hST) UG hUG hJG hqJ mJG hcJG
    ((NE.tailMeasure_unit hST).trans (NF.tailMeasure_unit hST).symm)
    NE.scalar NF.scalar s Measure.haar (NE.ambient_eq_smul hST d) Measure.haar (NF.ambient_eq_smul hST d)
    M M' hbox ν hν ν' hν'

end FullMatching
end Langlands.TraceFormula
