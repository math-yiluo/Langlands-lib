import Batteries.Tactic.OpenPrivate
import Langlands.Stabilization.TwistedElliptic.GoodPlaceAwayFactor
import Langlands.Stabilization.TwistedElliptic.ProjectionEventualSlice
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Separating and replacing a good finite coordinate -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported Pointwise

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open Global AdelicGroupPoints Automorphic.GroupSchemeFunctions
open private coordinateHull isCompact_coordinateHull from Langlands.Stabilization.TwistedElliptic.ProjectionEventualSlice

universe u

namespace FiniteCoordinate

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left] (v : FinitePlace F)

local notation "G" => AdelicGroupPoints F A
local notation "p" => atPlace F A (Sum.inr v)
local notation "j" => ofPlace F A (Sum.inr v)

/-- Retain only the indicated coordinate. -/
def keep : G →ₜ* G := (ofPlaceContinuous F A (.inr v)).comp p

theorem keep_apply (x : G) : keep v x = j (p x) := rfl

theorem at_keep (x : G) : p (keep v x) = p x := atPlace_ofPlace_same _ _ _ _

theorem away_keep (x : G) {w : Place F} (hw : w ≠ .inr v) :
    atPlace F A w (keep v x) = 1 := atPlace_ofPlace_of_ne _ _ _ _ hw _

theorem keep_keep (x : G) : keep v (keep v x) = keep v x := by
  rw [keep_apply v (keep v x), at_keep, keep_apply]

/-- Erase the indicated coordinate. -/
def erase : G →ₜ* G where
  toFun x := x * (keep v x)⁻¹
  map_one' := by rw [map_one, inv_one, one_mul]
  map_mul' x y := by
    apply ext_atPlace F A
    intro w
    by_cases hw : w = .inr v
    · subst w
      simp only [map_mul, map_inv, at_keep, mul_inv_cancel, one_mul]
    · simp only [map_mul, map_inv, away_keep v _ hw, inv_one, mul_one]
  continuous_toFun := continuous_id.mul (keep v (A := A)).continuous.inv

theorem erase_apply (x : G) : erase v x = x * (keep v x)⁻¹ := rfl

theorem erase_mul_keep (x : G) : erase v x * keep v x = x := inv_mul_cancel_right _ _

theorem erase_keep (x : G) : erase v (keep v x) = 1 := by rw [erase_apply, keep_keep, mul_inv_cancel]

theorem keep_erase (x : G) : keep v (erase v x) = 1 := by
  rw [erase_apply, map_mul, map_inv, keep_keep, mul_inv_cancel]

theorem erase_erase (x : G) : erase v (erase v x) = erase v x := by
  rw [erase_apply v (erase v x), keep_erase, inv_one, mul_one]

theorem erase_insert (l : PlaceGroupPoints F A (.inr v)) : erase v (j l) = 1 := by
  rw [erase_apply, keep_apply, atPlace_ofPlace_same, mul_inv_cancel]

theorem erase_at (x : G) : p (erase v x) = 1 := by rw [erase_apply, map_mul, map_inv, at_keep, mul_inv_cancel]

theorem finite_part (x : G) (hx : infinite F A x = 1) : ofFinite F A (finite F A x) = x := by
  rw [ofFinite_eq_pair, ← hx, pair_projections]

theorem infinite_keep (x : G) : infinite F A (keep v x) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F A).injective
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
  exact (away_keep v x (w := .inl w) (by simp)).trans
    (map_one (InfiniteAdelicGroupPoints.atPlace F A w)).symm

theorem erase_finite (b : FiniteAdelicGroupPoints F A) :
    ofFinite F A (finite F A (erase v (ofFinite F A b))) = erase v (ofFinite F A b) := by
  apply finite_part
  rw [erase_apply, map_mul, map_inv, infinite_keep, infinite_ofFinite, inv_one, one_mul]

theorem at_infinite (a : InfiniteAdelicGroupPoints F A) : p (ofInfinite F A a) = 1 := by
  change atFinitePlace F A v _ = 1
  rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]

/-- Both the original factorization and the zero-one property use the
same finite exceptional set, chosen independently of the argument of `f`. -/
theorem eventually_factor (f : C_c(G, ℂ)) (h1 : f 1 = 1) (hf : IsAdelicTestFunction F A f) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ x : G,
      f x = f (erase v x) * f (keep v x) ∧ (f (keep v x) = 0 ∨ f (keep v x) = 1) := by
  obtain ⟨J, ho, hj⟩ := hf.1.2.2
  have hU : finite F A ⁻¹' (J : Set _) ∈ 𝓝 1 :=
    (ho.preimage (finite F A).continuous).mem_nhds (by simp)
  have hc := isCompact_coordinateHull (f.hasCompactSupport.insert 1)
  obtain ⟨s, hs⟩ := (eventually_away_mem_nhds hc hU).exists
  filter_upwards [Sum.inr_injective.tendsto_cofinite.eventually s.finite_toSet.compl_mem_cofinite]
    with v hv
  have hfix (x : G) (hx : f x ≠ 0) (y : G) : f (y * keep v x) = f y := by
    have hm : finite F A (keep v x) ∈ J := by
      apply hs
      · intro w
        by_cases hw : w = .inr v
        · subst w
          exact ⟨x, Set.mem_insert_of_mem _ (subset_tsupport f hx), (at_keep v x).symm⟩
        · exact ⟨1, Set.mem_insert _ _, (map_one _).trans (away_keep v x hw).symm⟩
      · intro w hw
        exact away_keep v x (fun e => hv (e ▸ hw))
    simpa only [finite_part _ (infinite_keep v x)] using hj _ hm y
  intro x
  by_cases hx : f (keep v x) = 0
  · refine ⟨?_, Or.inl hx⟩
    rw [hx, mul_zero]
    by_contra h
    have he := hfix x h 1
    rw [one_mul, hx, h1] at he
    exact zero_ne_one he
  · have h (y : G) : f (y * keep v x) = f y := by
      simpa only [keep_keep] using hfix (keep v x) hx y
    have he : f (keep v x) = 1 := by simpa only [one_mul, h1] using h 1
    refine ⟨?_, Or.inr he⟩
    rw [he, mul_one, ← h (erase v x), erase_mul_keep]

variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  (i : L ≃ₜ* PlaceGroupPoints F A (.inr v))

def project : G →ₜ* L := (i.symm : PlaceGroupPoints F A (.inr v) →ₜ* L).comp p

local notation "q" => project v i

omit [IsTopologicalGroup L] in
/-- Support after inserting a local factor is bounded by a product of two compact sets. -/
theorem replacement_compact (f : C_c(G, ℂ)) (b : L → ℂ) {S : Set L}
    (hS : IsCompact S) (hb : Function.support b ⊆ S) :
    HasCompactSupport (fun g : G => f (erase v g) * b (q g)) := by
  have hj : Continuous (fun l => j (i l)) :=
    (ofPlaceContinuous F A (.inr v)).continuous.comp i.continuous
  refine HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.isCompact.mul (hS.image hj)) ?_
  intro g hg
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp (show f (erase v g) * b (q g) ≠ 0 from hg)
  refine ⟨erase v g, subset_tsupport _ h₁, keep v g, ⟨q g, hb h₂, ?_⟩, erase_mul_keep v g⟩
  change j (i (i.symm (p g))) = j (p g)
  rw [i.apply_symm_apply]

private theorem pair_product (a : InfiniteAdelicGroupPoints F A) (b : FiniteAdelicGroupPoints F A) :
    pair F A a b = ofInfinite F A a * ofFinite F A b := by
  rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]

omit [IsTopologicalGroup L] in
private theorem replacement_level (J : Subgroup (FiniteAdelicGroupPoints F A))
    (ho : IsOpen (J : Set (FiniteAdelicGroupPoints F A))) (K : OpenSubgroup L) :
    ∃ H : Subgroup (FiniteAdelicGroupPoints F A), IsOpen (H : Set (FiniteAdelicGroupPoints F A)) ∧
      ∀ l ∈ H, finite F A (erase v (ofFinite F A l)) ∈ J ∧ q (ofFinite F A l) ∈ K := by
  let r := (finite F A).comp ((erase v).comp (ofFinite F A))
  let s := (q).comp (ofFinite F A)
  refine ⟨J.comap r.toMonoidHom ⊓ K.toSubgroup.comap s.toMonoidHom,
    (ho.preimage r.continuous).inter (K.isOpen.preimage s.continuous), fun _ hl => hl⟩

/-- The inserted subgroup indicator preserves adelic smoothness and compact support. -/
theorem replacement_test (f : C_c(G, ℂ)) (hf : IsAdelicTestFunction F A f)
    (K : OpenSubgroup L) (hc : IsCompact (K : Set L)) :
    IsAdelicTestFunction F A (fun g : G => f (erase v g) *
      (K : Set L).indicator (fun _ => (1 : ℂ)) (q g)) := by
  let b := (K : Set L).indicator (fun _ => (1 : ℂ))
  have hb : Continuous b := K.isClopen.continuous_indicator continuous_const
  refine ⟨⟨(f.continuous.comp (erase v).continuous).mul (hb.comp (q).continuous), ?_, ?_⟩,
    replacement_compact v i f b hc (fun _ h => Set.mem_of_indicator_ne_zero h), ?_⟩
  · intro c
    have h := (InfinitePlotSmoothFunctions F A).smul_mem (b (q (ofFinite F A c)))
      (hf.1.2.1 (finite F A (erase v (ofFinite F A c))))
    convert h using 1
    funext a
    have he : erase v (ofInfinite F A a) = ofInfinite F A a := by
      rw [erase_apply, keep_apply, at_infinite, map_one, inv_one, mul_one]
    have hq : q (ofInfinite F A a) = 1 := by
      change i.symm (p (ofInfinite F A a)) = 1
      rw [at_infinite, map_one]
    simp only [functionInfiniteSlice, Pi.smul_apply, smul_eq_mul, pair_product, map_mul,
      he, hq, one_mul, erase_finite]
    exact mul_comm _ _
  · obtain ⟨J, ho, hJ⟩ := hf.1.2.2
    obtain ⟨H, hH, hl⟩ := replacement_level v i J ho K
    refine ⟨H, hH, fun l h g => ?_⟩
    obtain ⟨h₁, h₂⟩ := hl l h
    have he := hJ _ h₁ (erase v g)
    rw [erase_finite] at he
    simp only [map_mul, he]
    have hm : q g * q (ofFinite F A l) ∈ (K : Set L) ↔ q g ∈ (K : Set L) :=
      K.toSubgroup.mul_mem_cancel_right h₂
    by_cases hx : q g ∈ (K : Set L)
    · rw [Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hm.mp hx), Set.indicator_of_notMem hx]
  · obtain ⟨J, ho, hJ⟩ := hf.2.2
    obtain ⟨H, hH, hl⟩ := replacement_level v i J ho K
    refine ⟨H, hH, fun l h g => ?_⟩
    obtain ⟨h₁, h₂⟩ := hl l h
    have he := hJ _ h₁ (erase v g)
    rw [erase_finite] at he
    simp only [map_mul, he]
    have hm : q (ofFinite F A l) * q g ∈ (K : Set L) ↔ q g ∈ (K : Set L) :=
      K.toSubgroup.mul_mem_cancel_left h₂
    by_cases hx : q g ∈ (K : Set L)
    · rw [Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hm.mp hx), Set.indicator_of_notMem hx]

end FiniteCoordinate
end Langlands.Stabilization.TwistedElliptic.TraceDensity
