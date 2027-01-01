import Langlands.Stabilization.TwistedElliptic.GaugeOutside
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Integrating tests on a finite set of places -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic.GaugeQuotient
open GroupScheme Global Adelic AdelicGroupPoints TraceDensity
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {F : Type u} [Field F] [NumberField F]
  {K B H A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] {d : ℕ}

section Box
variable (s : Finset (Place F)) (l : GaugeLevel A d) (U : ∀ p, Set (PlaceGroupPoints F A p))

def sliceSet (p : Place F) : Set (AdelicGroupPoints F A) :=
  Subtype.val '' (topSliceEquiv p '' U p)

theorem sliceSet_sub (p : Place F) : sliceSet U p ⊆ Slice A p := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem sliceSet_pre (p : Place F) :
    (Subtype.val : Slice A p → _) ⁻¹' sliceSet U p = topSliceEquiv p '' U p :=
  Set.preimage_image_eq _ Subtype.val_injective

/-- The local conditions in `patch` are the product conditions in the box formula. -/
theorem patch_eq_box :
    patch s l U = box s (Subtype.val '' ((Subtype.val : outside
      (⊤ : Subgroup (AdelicGroupPoints F A)) s → _) ⁻¹' l.K)) (fun p _ => sliceSet U p) 0 := by
  let S : Subgroup (AdelicGroupPoints F A) := ⊤
  let C := (Subtype.val : outside S s → _) ⁻¹' l.K
  let E := (top_placewise (A := A)).split s
  let D := (Set.univ.pi fun p : s => (Subtype.val : Slice A p → _) ⁻¹' sliceSet U p) ×ˢ C
  have he := (top_placewise (A := A)).preimage_box s C (fun p _ => sliceSet U p) 0
    (fun p _ => sliceSet_sub U p)
  ext x
  let y : S := ⟨x, Subgroup.mem_top _⟩
  change _ ↔ y ∈ (Subtype.val : S → _) ⁻¹' box s (Subtype.val '' C) (fun p _ => sliceSet U p) 0
  rw [he]
  have hmem : y ∈ E '' D ↔ E.symm y ∈ D := by
    constructor
    · rintro ⟨a,ha,hy⟩
      rw [← hy, ContinuousMulEquiv.symm_apply_apply]; exact ha
    · intro hy
      exact ⟨_, hy, E.apply_symm_apply _⟩
  change _ ↔ y ∈ E '' D
  rw [hmem]
  have local_iff (p : s) : (E.symm y).1 p ∈ (Subtype.val : Slice A p → _) ⁻¹' sliceSet U p ↔
      atPlace F A p x ∈ U p := by
    rw [sliceSet_pre]
    have hloc : (E.symm y).1 p = topSliceEquiv (A := A) p.val (atPlace F A p.val x) := rfl
    rw [hloc]
    exact (topSliceEquiv (A := A) p.val).injective.mem_set_image
  exact ⟨fun hx => ⟨fun p _ => (local_iff p).mpr (hx.2 p p.property),hx.1⟩,
    fun hx => ⟨hx.2, fun p hp => (local_iff ⟨p,hp⟩).mp (hx.1 _ (Set.mem_univ _))⟩⟩

/-- The prescribed strip scale replaces the global measure in the gauge level. -/
theorem patch_mass {da : AdelicMeasure A} {x : ℝ} (ha : IsCovolume da x) :
    (da (patch s l U)).toReal = x / l.volume s * ∏ p ∈ s, mass l p (U p) := by
  have := l.reductive.smooth
  have := l.haar
  have := l.slice
  obtain ⟨c⟩ := top_placewise.boxMeasures isClosed_univ l.m l.dm
  let C := (Subtype.val : outside (⊤ : Subgroup (AdelicGroupPoints F A)) s → _) ⁻¹' l.K
  have hvol : l.volume s = l.t / (c.away s C).toReal := by
    have hp := (Finset.prod_pos (s := s) fun p _ => l.sliceMass_pos p).ne'
    rw [GaugeLevel.volume, l.mass_eq_away_mul_prod c, mul_div_mul_right _ _ hp]
  have htest := c.formula s C (fun p _ => sliceSet U p) 0 (fun p _ => sliceSet_sub U p)
  have hscale := IsCovolume.scale_cross l.reductive ha l.strip (patch s l U)
  rw [patch_eq_box, htest] at hscale
  simp only [sliceMass, sliceSet_pre] at hscale
  unfold mass
  rw [patch_eq_box, hvol, div_div_eq_mul_div]
  apply mul_left_cancel₀ l.strip.2.1.ne'
  rw [← hscale]
  field_simp [l.strip.2.1.ne']

end Box

section Integration
variable [IsAffine K.X.left]
    {i : K ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K} {db : AdelicMeasure B} {dh : AdelicMeasure H}

/-- Apply the assumed integral identity to indicators with constant fibre mass. -/
theorem integrate (hK : IsConnectedReductive K) (hdk : dk.IsHaarMeasure)
    (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (hint : QuotientIntegrates i π dk db dh)
    {U : Set (AdelicGroupPoints F K)} {V : Set (AdelicGroupPoints F B)}
    {W : Set (AdelicGroupPoints F H)} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hw : MeasurableSet W)
    (hf : Fibres (AdelicGroupPoints.map F K B i).toMonoidHom
      (AdelicGroupPoints.map F B H π).toMonoidHom U V W) :
    (db V).toReal = (dk U).toReal * (dh W).toReal := by
  have := hK.smooth
  have := AdelicGroupPoints.secondCountableTopology F K
  have : (Measure.haar : AdelicMeasure K).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 F K hK
  have : dk.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul dk (Measure.haar : AdelicMeasure K)]
    infer_instance
  let I := AdelicGroupPoints.map F K B i
  let P := AdelicGroupPoints.map F B H π
  have hker (y : AdelicGroupPoints F B) : P y = 1 ↔ ∃ t, I t = y :=
    exact_points i π hπ (CommAlgCat.of F (Adeles F)) y
  have key : (∫⁻ y, W.indicator (fun _ => dk U) y ∂dh) =
      ∫⁻ b, V.indicator (fun _ => (1 : ℝ≥0∞)) b ∂db := by
    apply hint _ _ (measurable_const.indicator hv) (measurable_const.indicator hw)
    constructor
    · intro y hy
      apply Set.indicator_of_notMem
      intro h
      obtain ⟨b,hb,_⟩ := hf.2 y h
      exact hy ⟨b,hb⟩
    · intro b
      change W.indicator _ (P b) = ∫⁻ t, V.indicator _ (I t * b) ∂dk
      by_cases h : P b ∈ W
      · rw [Set.indicator_of_mem h]
        obtain ⟨y,hy,hy'⟩ := hf.2 (P b) h
        change P y = P b at hy
        obtain ⟨a,ha⟩ := (hker (b * y⁻¹)).mp (by rw [map_mul, map_inv, hy, mul_inv_cancel])
        have he : (fun t => V.indicator (fun _ => (1 : ℝ≥0∞)) (I t * b)) =
            fun t => U.indicator (fun _ => 1) (t * a) := by
          funext t
          have hiff : I t * b ∈ V ↔ t * a ∈ U := by
            rw [← hy' (t * a)]
            change _ ↔ I (t * a) * y ∈ V
            rw [map_mul, ha, mul_assoc, inv_mul_cancel_right]
          by_cases ht : t * a ∈ U
          · rw [Set.indicator_of_mem (hiff.mpr ht), Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem (mt hiff.mp ht), Set.indicator_of_notMem ht]
        rw [he, lintegral_mul_right_eq_self, lintegral_indicator_const hu, one_mul]
      · have hn (t) : I t * b ∉ V := by
          intro ht
          have hh : P (I t * b) ∈ W := hf.1 ht
          rw [map_mul, (hker _).mpr ⟨t,rfl⟩, one_mul] at hh
          exact h hh
        simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (hn _), lintegral_zero]
  rw [lintegral_indicator_const hw, lintegral_indicator_const hv, one_mul] at key
  rw [← key, ENNReal.toReal_mul]

end Integration
end Langlands.Stabilization.TwistedElliptic.GaugeQuotient
