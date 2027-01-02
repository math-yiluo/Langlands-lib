import Langlands.Stabilization.TwistedElliptic.AwayDiagonalIntegrability
import Langlands.Stabilization.TwistedElliptic.GoodPlaceFibreExpansion
import Langlands.Global.PrimitiveAdelicMinimum

/-! # A finite partition of the nonidentity diagonal by rational labels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity
open HarmonicAnalysis (SchwartzBruhat)

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {L : Type u} [Group L] [TopologicalSpace L]
  {Z : Type u}

private theorem finite_labels (p : AdelicGroupPoints F A →ₜ* L) (c : L → Z)
    (hr : HasRationalLabels p c) (f : AdelicGroupPoints F A → ℂ) (hf : HasCompactSupport f) :
    ∃ s : Finset Z, ∀ (q : rationalSubgroup F A) (x : AdelicGroupPoints F A),
      f (x⁻¹ * q.val * x) ≠ 0 → c (p (x⁻¹ * q.val * x)) ∈ s := by
  classical
  obtain ⟨n, J, r, hJ, he⟩ := hr
  have hs := PrimitiveAdelicHeight.finite_inter_rational_range F n _ (hf.isCompact.image hJ)
  have ht := hs.preimage (PrimitiveAdelicHeight.rational_injective F n).injOn
  refine ⟨(ht.image r).toFinset, fun q x h => ?_⟩
  obtain ⟨t, hj, hc⟩ := he q x
  exact (ht.image r).mem_toFinset.mpr ⟨t, ⟨⟨_, subset_tsupport _ h, hj⟩, t, rfl⟩, hc.symm⟩

variable [TopologicalSpace Z] [TotallySeparatedSpace Z]

private theorem clopen_cut (s : Finset Z) (z : Z) :
    ∃ U : Set Z, IsClopen U ∧ ∀ t ∈ s, t ∈ U ↔ t = z := by
  classical
  have h (t : Z) : ∃ U : Set Z, IsClopen U ∧ z ∈ U ∧ (t ∈ U → t = z) := by
    by_cases he : z = t
    · exact ⟨Set.univ, isClopen_univ, Set.mem_univ _, fun _ => he.symm⟩
    obtain ⟨U, hU, hz, ht⟩ := exists_isClopen_of_totally_separated he
    exact ⟨U, hU, hz, fun hm => (ht hm).elim⟩
  choose U hU hz ht using h
  refine ⟨⋂ t ∈ s, U t, isClopen_biInter_finset (fun t _ => hU t), fun t hts => ?_⟩
  simp only [Set.mem_iInter]
  exact ⟨fun hm => ht t (hm t hts), fun e i _ => e.symm ▸ hz i⟩

private theorem localize_test (p : AdelicGroupPoints F A →ₜ* L)
    (w : AdelicGroupPoints F A → ℂ) (c : L → Z) (hc : Continuous c) (b : SchwartzBruhat L)
    (s : Finset Z) (z : Z) :
    ∃ t : SchwartzBruhat L, ∀ g, (w g * b (p g) ≠ 0 → c (p g) ∈ s) →
      ({z} : Set Z).indicator (fun _ => (w g * b (p g)).re) (c (p g)) = (w g * t (p g)).re := by
  obtain ⟨U, hU, hu⟩ := clopen_cut s z
  let χ := LocallyConstant.charFn ℂ (hU.preimage hc)
  refine ⟨⟨(b : L → ℂ) * χ, b.locallyConstant.mul χ.isLocallyConstant,
    b.hasCompactSupport.mul_right⟩, fun g hs => ?_⟩
  change _ = (w g * (b (p g) * χ (p g))).re
  rw [← mul_assoc]
  by_cases he : w g * b (p g) = 0
  · simp [he]
  have heq := hu _ (hs he)
  by_cases h : c (p g) = z
  · have hv : χ (p g) = 1 := (LocallyConstant.charFn_eq_one ℂ _ _).mpr (heq.mpr h)
    rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h), hv, mul_one]
  · have hv : χ (p g) = 0 := (LocallyConstant.charFn_eq_zero ℂ _ _).mpr (mt heq.mp h)
    rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp h), hv, mul_zero, Complex.zero_re]

end TraceDensity

set_option maxHeartbeats 600000 in
/-- A rational invariant partitions the integrated real remainder into finitely many fibres. -/
theorem goodPlaceFibreExpansion : GoodPlaceFibreExpansionStatement.{u} := by
  classical
  intro F _ _ A d a hA D hD L _ _ _ _ _ _ p j hj w hw Z _ _ c hc hr b
  let G := AdelicGroupPoints F A
  let f : G → ℂ := fun g => w g * b (p g)
  let cut : Z → G → ℝ := fun z g => ({z} : Set Z).indicator (fun _ => (f g).re) (c (p g))
  obtain ⟨s, hs⟩ := finite_labels p c hr f (hw.2.2.2.1 b)
  have hs1 : f 1 ≠ 0 → c (p 1) ∈ s := by simpa using hs 1 1
  have htest (z : Z) :
      (∀ x : G, Summable (fun q : rationalSubgroup F A => cut z (x⁻¹ * q.val * x))) ∧
      IntegrableOn (fibreDiagonal p w c b z) D (a.m.map Subtype.val) := by
    obtain ⟨t, ht⟩ := localize_test p w c hc b s z
    let g : G → ℝ := fun y => (w y * t (p y)).re
    have he (x : G) : (fun q : rationalSubgroup F A => cut z (x⁻¹ * q.val * x)) =
        fun q : rationalSubgroup F A => g (x⁻¹ * q.val * x) := funext fun q => ht _ (hs q x)
    obtain ⟨hsum, hint⟩ := a.integrable_awayDiagonal hA D hD p j hj w hw t
    refine ⟨fun x => by rw [he x]; exact hsum x, ?_⟩
    have heq : fibreDiagonal p w c b z = traceRemainder (F := F) (A := A) g := by
      funext x
      change traceRemainder (F := F) (A := A) (cut z) x = _
      have he1 : cut z 1 = g 1 := ht 1 hs1
      rw [traceRemainder, traceRemainder, he x, he1]
    rw [heq]
    exact hint
  have hz (z : Z) (hz : z ∉ s) : fibreDiagonal p w c b z = 0 := by
    have he (g : G) (hg : f g ≠ 0 → c (p g) ∈ s) : cut z g = 0 := by
      by_cases h : f g = 0
      · simp [cut, h]
      have hn : c (p g) ∉ ({z} : Set Z) := fun hm => hz ((Set.mem_singleton_iff.mp hm) ▸ hg h)
      exact Set.indicator_of_notMem hn _
    funext x
    change traceRemainder (F := F) (A := A) (cut z) x = 0
    rw [traceRemainder, he 1 hs1, tsum_congr (fun q => he _ (hs q x)), tsum_zero, sub_zero]
  refine ⟨s.finite_toSet.subset (fun z h => Classical.byContradiction fun hn => h (hz z hn)),
    fun z => (htest z).2, ?_⟩
  have hcut (g : G) (hg : f g ≠ 0 → c (p g) ∈ s) : ∑ z ∈ s, cut z g = (f g).re := by
    by_cases h : f g = 0
    · simp [cut, h]
    rw [Finset.sum_eq_single_of_mem _ (hg h)]
    · simp [cut]
    · intro z _ hne
      exact Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (Ne.symm hne)) _
  have he (x : G) : ∑ z ∈ s, fibreDiagonal p w c b z x =
      traceRemainder (F := F) (A := A) (fun g => (f g).re) x := by
    change ∑ z ∈ s, traceRemainder (F := F) (A := A) (cut z) x = _
    simp only [traceRemainder, Finset.sum_sub_distrib]
    rw [hcut 1 hs1, ← Summable.tsum_finsetSum
      (f := fun z (q : rationalSubgroup F A) => cut z (x⁻¹ * q.val * x))
      (s := s) (fun z _ => (htest z).1 x)]
    exact congrArg (· - (f 1).re) (tsum_congr fun q => hcut _ (hs q x))
  have heq : a.awayRemainder D p w b =
      ∑ z ∈ s, ∫ x in D, fibreDiagonal p w c b z x ∂(a.m.map Subtype.val) := by
    rw [← integral_finsetSum s (f := fibreDiagonal p w c b) (fun z _ => (htest z).2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (he x).symm)
  rw [heq]
  exact hasSum_sum_of_ne_finset_zero (fun z h => by rw [hz z h]; simp)

end Langlands.Stabilization.TwistedElliptic
