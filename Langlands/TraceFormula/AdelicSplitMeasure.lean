import Langlands.TraceFormula.AdelicOrbitalSplit
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Global.AdelicLocalCharacterNorm
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Product measures on split adelic points

For an affine group scheme `G` over a number field, locally of finite type, a finite set `T`
of places and an enumeration `e : Fin m ≃ T`, the product of local measures at the places of
`T` and of a measure on `G(𝔸_F)^T`, transported to `G(𝔸_F)`, is computed on boxes.  Enlarging
`T` by places where the local measures give the local units volume one and normalizing the
tail by volume one on its units does not change the product measure.  See
`AdelicSplitMeasure.md`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter Topology MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints

section HaarUnique

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Two Haar measures agreeing, with finite positive value, on one set are equal. -/
theorem haar_eq_of_eq_on (μ μ' : Measure X) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {B : Set X} (hpos : 0 < μ B) (hfin : μ B < ⊤) (h : μ' B = μ B) : μ' = μ := by
  have hsm := Measure.isMulLeftInvariant_eq_smul μ' μ
  have hB : μ' B = (Measure.haarScalarFactor μ' μ : ℝ≥0∞) * μ B := by
    conv_lhs => rw [hsm]
    rfl
  rw [h] at hB
  have hc : (Measure.haarScalarFactor μ' μ : ℝ≥0∞) = 1 := by
    have h1 : (Measure.haarScalarFactor μ' μ : ℝ≥0∞) * μ B = 1 * μ B := by
      rw [one_mul]; exact hB.symm
    exact (ENNReal.mul_left_inj hpos.ne' hfin.ne).mp h1
  rw [hsm]
  have : Measure.haarScalarFactor μ' μ = 1 := by exact_mod_cast hc
  rw [this, one_smul]

end HaarUnique

section Adelic

open scoped CategoryTheory.MonObj

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Local point groups are second countable, as closed subgroups of the adelic points. -/
instance placeGroupPoints_secondCountable (i : Place F) :
    SecondCountableTopology (PlaceGroupPoints F G i) :=
  (isClosedEmbedding_ofPlace F G i).isEmbedding.secondCountableTopology

instance awayKernel_locallyCompact (T : Finset (Place F)) :
    LocallyCompactSpace (awayKernel F G T) :=
  (isClosed_awayKernel F G T).locallyCompactSpace

instance awayKernel_secondCountable (T : Finset (Place F)) :
    SecondCountableTopology (awayKernel F G T) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance awayKernel_borelSpace (T : Finset (Place F)) : BorelSpace (awayKernel F G T) :=
  Subtype.borelSpace _

variable (T : Finset (Place F)) {m : ℕ} (e : Fin m ≃ T)


/-- The transported product of local measures at the places of `T` and a measure on
`G(𝔸_F)^T`. -/
def splitProductMeasure (μloc : ∀ k : Fin m, Measure (PlaceGroupPoints F G (e k)))
    (μJ : Measure (awayKernel F G T)) : Measure (AdelicGroupPoints F G) :=
  Measure.map (finiteSetDecompositionFin F G T e) ((Measure.pi μloc).prod μJ)

theorem preimage_finiteSetDecompositionFin_box (B : ∀ k : Fin m, Set (PlaceGroupPoints F G (e k)))
    (BJ : Set (awayKernel F G T)) :
    (finiteSetDecompositionFin F G T e) ⁻¹'
        {x | (∀ k, atPlace F G (e k) x ∈ B k) ∧
          ((finiteSetDecompositionFin F G T e).symm x).2 ∈ BJ} =
      Set.pi Set.univ B ×ˢ BJ := by
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, atPlace_finiteSetDecompositionFin_of_mem,
    ContinuousMulEquiv.symm_apply_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]

theorem splitProductMeasure_box (μloc : ∀ k : Fin m, Measure (PlaceGroupPoints F G (e k)))
    [∀ k, SigmaFinite (μloc k)] (μJ : Measure (awayKernel F G T)) [SigmaFinite μJ]
    (B : ∀ k : Fin m, Set (PlaceGroupPoints F G (e k))) (hB : ∀ k, MeasurableSet (B k))
    (BJ : Set (awayKernel F G T)) (hBJ : MeasurableSet BJ) :
    splitProductMeasure F G T e μloc μJ
        {x | (∀ k, atPlace F G (e k) x ∈ B k) ∧
          ((finiteSetDecompositionFin F G T e).symm x).2 ∈ BJ} =
      (∏ k, μloc k (B k)) * μJ BJ := by
  have hD : Measurable (finiteSetDecompositionFin F G T e :
      ((∀ k : Fin m, PlaceGroupPoints F G (e k)) × awayKernel F G T) → AdelicGroupPoints F G) :=
    (finiteSetDecompositionFin F G T e).continuous.measurable
  have hDs : Measurable ((finiteSetDecompositionFin F G T e).symm :
      AdelicGroupPoints F G → ((∀ k : Fin m, PlaceGroupPoints F G (e k)) × awayKernel F G T)) :=
    (finiteSetDecompositionFin F G T e).symm.continuous.measurable
  have hmeas : MeasurableSet {x | (∀ k, atPlace F G (e k) x ∈ B k) ∧
      ((finiteSetDecompositionFin F G T e).symm x).2 ∈ BJ} := by
    have : {x | (∀ k, atPlace F G (e k) x ∈ B k) ∧
        ((finiteSetDecompositionFin F G T e).symm x).2 ∈ BJ} =
        (finiteSetDecompositionFin F G T e).symm ⁻¹' (Set.pi Set.univ B ×ˢ BJ) := by
      rw [← preimage_finiteSetDecompositionFin_box]
      ext x
      simp only [Set.mem_preimage, ContinuousMulEquiv.apply_symm_apply]
    rw [this]
    exact hDs ((MeasurableSet.univ_pi hB).prod hBJ)
  rw [splitProductMeasure, Measure.map_apply hD hmeas, preimage_finiteSetDecompositionFin_box,
    Measure.prod_prod, Measure.pi_pi]

instance splitProductMeasure_isHaarMeasure
    (μloc : ∀ k : Fin m, Measure (PlaceGroupPoints F G (e k))) [∀ k, (μloc k).IsHaarMeasure]
    (μJ : Measure (awayKernel F G T)) [μJ.IsHaarMeasure] :
    (splitProductMeasure F G T e μloc μJ).IsHaarMeasure :=
  (finiteSetDecompositionFin F G T e).isHaarMeasure_map _

/-- The set of adelic points with components in `B i` at the places of `S` and in the local
units `U i` elsewhere. -/
def adelicBoxSet (S : Finset (Place F)) (B : ∀ i, Set (PlaceGroupPoints F G i))
    (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i)) : Set (AdelicGroupPoints F G) :=
  {x | (∀ i ∈ S, atPlace F G i x ∈ B i) ∧ ∀ i ∉ S, atPlace F G i x ∈ U i}

theorem adelicBoxSet_eq_split (B : ∀ i, Set (PlaceGroupPoints F G i))
    (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i)) :
    adelicBoxSet F G T B U =
      {x | (∀ k, atPlace F G (e k) x ∈ B (e k)) ∧
        ((finiteSetDecompositionFin F G T e).symm x).2 ∈
          (awayUnitSubgroup (T := T) U : Set (awayKernel F G T))} := by
  ext x
  simp only [adelicBoxSet, Set.mem_ofPred_eq, SetLike.mem_coe, mem_awayUnitSubgroup]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => h1 _ (e k).property, fun i hi => by
      rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem F G T e x hi]; exact h2 i hi⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => by
      rw [← atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem F G T e x hi]; exact h2 i hi⟩
    obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
    have := h1 k
    rw [hk] at this
    exact this

theorem splitProductMeasure_adelicBoxSet
    (μloc : ∀ i, Measure (PlaceGroupPoints F G i)) [∀ i, SigmaFinite (μloc i)]
    (μJ : Measure (awayKernel F G T)) [SigmaFinite μJ]
    (B : ∀ i, Set (PlaceGroupPoints F G i)) (hB : ∀ i, MeasurableSet (B i))
    (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i))
    (hJ : MeasurableSet (awayUnitSubgroup (T := T) U : Set (awayKernel F G T))) :
    splitProductMeasure F G T e (fun k => μloc (e k)) μJ (adelicBoxSet F G T B U) =
      (∏ i ∈ T, μloc i (B i)) * μJ (awayUnitSubgroup (T := T) U : Set (awayKernel F G T)) := by
  rw [adelicBoxSet_eq_split F G T e, splitProductMeasure_box F G T e _ μJ (fun k => B (e k))
    (fun k => hB _) _ hJ]
  congr 1
  rw [← Finset.prod_coe_sort T]
  exact Equiv.prod_comp e (fun i : T => μloc i (B i))

/-- Enlarging the finite set of places by places where the local measures give the local units
volume one, with tails normalized by volume one on their units, does not change the product
measure. -/
theorem splitProductMeasure_enlarge (S S' : Finset (Place F)) (hSS' : S ⊆ S') {m m' : ℕ}
    (eS : Fin m ≃ S) (eS' : Fin m' ≃ S')
    (μloc : ∀ i, Measure (PlaceGroupPoints F G i)) [∀ i, (μloc i).IsHaarMeasure]
    (U : ∀ i : Place F, Subgroup (PlaceGroupPoints F G i))
    (hUmeas : ∀ i, MeasurableSet (U i : Set (PlaceGroupPoints F G i)))
    (hU1 : ∀ i ∈ S', i ∉ S → μloc i (U i) = 1)
    (μJ : Measure (awayKernel F G S)) [μJ.IsHaarMeasure]
    (hJmeas : MeasurableSet (awayUnitSubgroup (T := S) U : Set (awayKernel F G S)))
    (hμJ : μJ (awayUnitSubgroup (T := S) U : Set (awayKernel F G S)) = 1)
    (μJ' : Measure (awayKernel F G S')) [μJ'.IsHaarMeasure]
    (hJmeas' : MeasurableSet (awayUnitSubgroup (T := S') U : Set (awayKernel F G S')))
    (hμJ' : μJ' (awayUnitSubgroup (T := S') U : Set (awayKernel F G S')) = 1) :
    splitProductMeasure F G S' eS' (fun k => μloc (eS' k)) μJ' =
      splitProductMeasure F G S eS (fun k => μloc (eS k)) μJ := by
  classical
  -- compact neighbourhoods of the identity at the places of `S`
  have hK : ∀ i : Place F, ∃ K : Set (PlaceGroupPoints F G i), IsCompact K ∧ K ∈ 𝓝 1 :=
    fun i => exists_compact_mem_nhds 1
  choose K hKc hKn using hK
  let B : ∀ i, Set (PlaceGroupPoints F G i) := fun i => if i ∈ S then K i else U i
  have hBmeas : ∀ i, MeasurableSet (B i) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [B, hi, ite_true]
      exact (hKc i).isClosed.measurableSet
    · simp only [B, hi, ite_false]
      exact hUmeas i
  have hbox : adelicBoxSet F G S B U = adelicBoxSet F G S' B U := by
    ext x
    simp only [adelicBoxSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => ?_, fun i hi => h2 i (fun h => hi (hSS' h))⟩
      by_cases hiS : i ∈ S
      · exact h1 i hiS
      · have := h2 i hiS
        simpa [B, hiS] using this
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => h1 i (hSS' hi), fun i hi => ?_⟩
      by_cases hiS' : i ∈ S'
      · have := h1 i hiS'
        simpa [B, hi] using this
      · exact h2 i hiS'
  have hvalS := splitProductMeasure_adelicBoxSet F G S eS μloc μJ B hBmeas U hJmeas
  have hvalS' := splitProductMeasure_adelicBoxSet F G S' eS' μloc μJ' B hBmeas U hJmeas'
  have hprod : (∏ i ∈ S', μloc i (B i)) = ∏ i ∈ S, μloc i (B i) := by
    rw [← Finset.prod_sdiff hSS']
    have h1 : ∏ i ∈ S' \ S, μloc i (B i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_sdiff] at hi
      simp only [B, hi.2, ite_false]
      exact hU1 i hi.1 hi.2
    rw [h1, one_mul]
  have hpos : 0 < splitProductMeasure F G S eS (fun k => μloc (eS k)) μJ (adelicBoxSet F G S B U) ∧
      splitProductMeasure F G S eS (fun k => μloc (eS k)) μJ (adelicBoxSet F G S B U) < ⊤ := by
    rw [hvalS, hμJ, mul_one]
    constructor
    · rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i hi
      simp only [B, hi, ite_true]
      exact (Measure.measure_pos_of_mem_nhds (μloc i) (hKn i)).ne'
    · apply ENNReal.prod_lt_top
      intro i hi
      simp only [B, hi, ite_true]
      exact (hKc i).measure_lt_top
  refine haar_eq_of_eq_on _ _ hpos.1 hpos.2 ?_
  rw [← hbox] at hvalS'
  rw [hvalS', hvalS, hμJ, hμJ', hprod]

end Adelic

end Langlands.TraceFormula
