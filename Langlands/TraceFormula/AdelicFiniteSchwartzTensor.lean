import Langlands.Global.AdelicLocalDensity
import Langlands.Global.AdelicGroupProduct
import Langlands.Representation.Hecke.TestFunction
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Finite adelic Schwartz tensors with a prescribed localSubgroups family -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField Pointwise Topology

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Hecke

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]

local notation "Af" => FiniteAdelicGroupPoints K G
local notation "A" => AdelicGroupPoints K G

private local instance : DecidableEq (FinitePlace K) := Classical.decEq _
private local instance : DecidableEq (Place K) := Classical.decEq _

/-- Project the finite adelic point to its point over the indicated completion. -/
def finiteTensorProjection (v : FinitePlace K) : Af →ₜ* (PlaceGroupPoints K G (.inr v)) :=
  (atPlace K G (.inr v)).comp (ofFinite K G)

@[simp]
theorem finiteTensorProjection_finite (v : FinitePlace K) (x : A) :
    finiteTensorProjection K G v (finite K G x) = atPlace K G (.inr v) x := by
  apply G.affinePointEvaluation_injective
  funext a
  change G.affinePointEvaluation (placeCompletion K (.inr v))
      (atPlace K G (.inr v) (ofFinite K G (finite K G x))) a =
    G.affinePointEvaluation (placeCompletion K (.inr v)) (atPlace K G (.inr v) x) a
  rw [atPlace_evaluation, atPlace_evaluation, ofFinite_eq_pair]
  change _ = (G.affinePointEvaluation (CommAlgCat.of K (Adeles K)) x a).2 v
  change ((G.affinePointEvaluation (CommAlgCat.of K (Adeles K))
    (G.affinePointPair (CommAlgCat.of K (NumberField.InfiniteAdeleRing K))
      (CommAlgCat.of K (FiniteAdeleRing (𝓞 K) K)) 1 (finite K G x)) a).2 v) = _
  erw [G.affinePointPair_evaluation]
  change (G.affinePointEvaluation (CommAlgCat.of K (FiniteAdeleRing (𝓞 K) K))
    (G.affinePointMap (CommAlgCat.ofHom
      (AlgHom.snd K (NumberField.InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))) x) a) v = _
  rw [G.affinePointEvaluation_map]
  rfl

variable (s : Finset (FinitePlace K)) (localSubgroups : (v : FinitePlace K) → Subgroup (PlaceGroupPoints K G (.inr v)))

/-- The subgroup imposing the integral condition outside the retained finite places. -/
def finiteTensorTail (localSubgroups : (v : FinitePlace K) → Subgroup (PlaceGroupPoints K G (.inr v))) : Subgroup Af where
  carrier := {x | ∀ (v : FinitePlace K), v ∉ s → finiteTensorProjection K G v x ∈ localSubgroups v}
  one_mem' := fun v _ => by rw [map_one]; exact (localSubgroups v).one_mem
  mul_mem' {x y} hx hy := fun v hv => by
    rw [map_mul]
    exact (localSubgroups v).mul_mem (hx v hv) (hy v hv)
  inv_mem' {x} hx := fun v hv => by
    rw [map_inv]
    exact (localSubgroups v).inv_mem (hx v hv)

@[simp]
theorem mem_finiteTensorTail (x : Af) :
    x ∈ finiteTensorTail K G s localSubgroups ↔ ∀ v ∉ s, finiteTensorProjection K G v x ∈ localSubgroups v :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compact_retained_part (C : ∀ v, Set (PlaceGroupPoints K G (.inr v)))
    (hc : ∀ v ∈ s, IsCompact (C v)) :
    ∃ B : Set Af, IsCompact B ∧ ∀ x : Af,
      (∀ v ∈ s, finiteTensorProjection K G v x ∈ C v) →
      finite K G (truncate K G (s.image (Sum.inr : FinitePlace K → Place K)) (ofFinite K G x)) ∈ B := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1}, isCompact_singleton, fun x _ => ?_⟩
    simp
  | @insert v s hv ih =>
    obtain ⟨B, hB, hb⟩ := ih (fun w hw => hc w (Finset.mem_insert_of_mem hw))
    let p : PlaceGroupPoints K G (.inr v) → Af := fun z => finite K G (ofPlace K G (.inr v) z)
    let D := p '' C v
    have hD : IsCompact D := (hc v (Finset.mem_insert_self v s)).image
      ((finite K G).continuous.comp (continuous_ofPlace K G (.inr v)))
    refine ⟨D * B, hD.mul hB, fun x hx => ?_⟩
    have hv' : (Sum.inr v : Place K) ∉ s.image Sum.inr := by simpa using hv
    rw [Finset.image_insert, truncate_insert K G _ _ _ hv', map_mul]
    exact Set.mul_mem_mul ⟨_, hx v (Finset.mem_insert_self v s), rfl⟩
      (hb x (fun w hw => hx w (Finset.mem_insert_of_mem hw)))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compact_coordinate_bound
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (C : ∀ v, Set (PlaceGroupPoints K G (.inr v))) (hc : ∀ v ∈ s, IsCompact (C v)) :
    ∃ D : Set Af, IsCompact D ∧ ∀ x ∈ finiteTensorTail K G s localSubgroups,
      (∀ v ∈ s, finiteTensorProjection K G v x ∈ C v) → x ∈ D := by
  obtain ⟨B, hB, hb⟩ := exists_compact_retained_part K G s C hc
  let V := {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v}
  refine ⟨B * V, hB.mul hU, fun x hx hC => ?_⟩
  let r := finite K G (truncate K G (s.image (Sum.inr : FinitePlace K → Place K)) (ofFinite K G x))
  have hr : r ∈ B := hb x hC
  have hs : r⁻¹ * x ∈ V := by
    intro v
    rw [map_mul, map_inv]
    have hcoord : finiteTensorProjection K G v r =
        if v ∈ s then finiteTensorProjection K G v x else 1 := by
      dsimp only [r]
      rw [finiteTensorProjection_finite, atPlace_truncate]
      have hv : (Sum.inr v : Place K) ∈ s.image Sum.inr ↔ v ∈ s := by simp
      simp only [hv]
      rfl
    rw [hcoord]
    split_ifs with hv
    · rw [inv_mul_cancel]
      exact (localSubgroups v).one_mem
    · rw [inv_one, one_mul]
      exact (mem_finiteTensorTail K G s localSubgroups x).mp hx v hv
  rw [← mul_inv_cancel_left r x]
  exact Set.mul_mem_mul hr hs

/-- Take the finite tensor on the retained places and the integral indicator
away from them. The integral family is supplied through its adelic topology. -/
def finiteSchwartzTensor (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) : SchwartzBruhat Af := by
  let P (x : Af) := ∏ v ∈ s, f v (finiteTensorProjection K G v x)
  let T := (finiteTensorTail K G s localSubgroups : Set Af)
  refine ⟨T.indicator P, ?_, ?_⟩
  · have hP : IsLocallyConstant P := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have he : ∀ᶠ y in nhds x, ∀ v : s,
          f v (finiteTensorProjection K G v y) = f v (finiteTensorProjection K G v x) :=
        Filter.eventually_all.mpr fun v => ((f v).locallyConstant.comp_continuous
          (finiteTensorProjection K G v).continuous).eventually_eq x
      filter_upwards [he] with y hy
      exact Finset.prod_congr rfl fun v hv => hy ⟨v, hv⟩
    let fLocal : LocallyConstant Af ℂ := ⟨P, hP⟩
    exact (LocallyConstant.indicator fLocal hTail).isLocallyConstant
  · obtain ⟨D, hD, hb⟩ := exists_compact_coordinate_bound K G s localSubgroups hU
      (fun v => tsupport (f v : PlaceGroupPoints K G (.inr v) → ℂ)) (fun v _ => (f v).hasCompactSupport)
    refine HasCompactSupport.intro hD fun x hx => ?_
    by_contra hne
    have ht : x ∈ T := by
      by_contra hnot
      exact hne (Set.indicator_of_notMem hnot P)
    have hp : P x ≠ 0 := by simpa only [Set.indicator_of_mem ht] using hne
    exact hx (hb x ht fun v hv => subset_tsupport _ fun hzero =>
      hp (Finset.prod_eq_zero hv hzero))

@[simp]
theorem finiteSchwartzTensor_apply (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) (x : Af) :
    finiteSchwartzTensor K G s localSubgroups hTail hU f x =
      (finiteTensorTail K G s localSubgroups : Set Af).indicator
        (fun y => ∏ v ∈ s, f v (finiteTensorProjection K G v y)) x := rfl

/-- Evaluating the finite tensor on a full adelic point uses its actual local coordinates. -/
theorem finiteSchwartzTensor_apply_finite
    (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) (x : A) :
    finiteSchwartzTensor K G s localSubgroups hTail hU f (finite K G x) =
      {z : A | ∀ v ∉ s, atPlace K G (Sum.inr v) z ∈ localSubgroups v}.indicator
        (fun z => ∏ v ∈ s, f v (atPlace K G (.inr v) z)) x := by
  rw [finiteSchwartzTensor_apply]
  let C : Set A := {z : A | ∀ v ∉ s, atPlace K G (Sum.inr v) z ∈ localSubgroups v}
  have h : finite K G x ∈ finiteTensorTail K G s localSubgroups ↔ x ∈ C := by
    simp only [C, Set.mem_ofPred_eq, mem_finiteTensorTail, finiteTensorProjection_finite]
  by_cases hx : x ∈ C
  · rw [Set.indicator_of_mem (h.mpr hx), Set.indicator_of_mem hx]
    simp only [finiteTensorProjection_finite]
  · rw [Set.indicator_of_notMem (h.not.mpr hx), Set.indicator_of_notMem hx]

/-- The finite tensor with the factor at a distinguished place removed and the original
integral tail retained. -/
def finiteSchwartzTensorExterior (v : FinitePlace K)
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) : Af → ℂ :=
  (finiteTensorTail K G s localSubgroups : Set Af).indicator
    (fun x => ∏ w ∈ s.erase v, f w (finiteTensorProjection K G w x))

/-- The distinguished factor multiplies the exterior evaluated on the same finite point. -/
theorem finiteSchwartzTensor_eq_local_mul_exterior
    (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) {v : FinitePlace K} (hv : v ∈ s)
    (x : Af) : finiteSchwartzTensor K G s localSubgroups hTail hU f x =
      f v (finiteTensorProjection K G v x) * finiteSchwartzTensorExterior K G s localSubgroups v f x := by
  rw [finiteSchwartzTensor_apply, finiteSchwartzTensorExterior]
  by_cases hx : x ∈ finiteTensorTail K G s localSubgroups
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact (Finset.mul_prod_erase s (fun w => f w (finiteTensorProjection K G w x)) hv).symm
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- Inserting a point at the removed place fixes the finite exterior. -/
theorem finiteSchwartzTensorExterior_mul_ofPlace
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))) {v : FinitePlace K} (hv : v ∈ s)
    (x : A) (z : PlaceGroupPoints K G (.inr v)) :
    finiteSchwartzTensorExterior K G s localSubgroups v f (finite K G (x * ofPlace K G (.inr v) z)) =
      finiteSchwartzTensorExterior K G s localSubgroups v f (finite K G x) := by
  have hcoord (w : FinitePlace K) (hw : w ≠ v) :
      finiteTensorProjection K G w (finite K G (x * ofPlace K G (.inr v) z)) =
        finiteTensorProjection K G w (finite K G x) := by
    rw [finiteTensorProjection_finite, finiteTensorProjection_finite, map_mul,
      atPlace_ofPlace_of_ne K G (.inr v) (.inr w) (fun h => hw (Sum.inr.inj h)), mul_one]
  have hmem : finite K G (x * ofPlace K G (.inr v) z) ∈ finiteTensorTail K G s localSubgroups ↔
      finite K G x ∈ finiteTensorTail K G s localSubgroups := by
    simp only [mem_finiteTensorTail]
    exact forall_congr' fun w => imp_congr_right fun hw => by
      rw [hcoord w (fun h => hw (h.symm ▸ hv))]
  unfold finiteSchwartzTensorExterior
  by_cases hx : finite K G x ∈ finiteTensorTail K G s localSubgroups
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
    apply Finset.prod_congr rfl
    intro w hw
    rw [hcoord w (Finset.ne_of_mem_erase hw)]
  · rw [Set.indicator_of_notMem (hmem.not.mpr hx), Set.indicator_of_notMem hx]

/-- The level imposing the supplied compact open conditions at retained places
and the same integral conditions away from them. -/
def finiteSchwartzTensorLevel (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (V : (v : FinitePlace K) → OpenSubgroup (PlaceGroupPoints K G (.inr v))) : OpenSubgroup Af where
  carrier := {x | (∀ v ∈ s, finiteTensorProjection K G v x ∈ V v) ∧
    x ∈ finiteTensorTail K G s localSubgroups}
  one_mem' := ⟨fun v _ => by rw [map_one]; exact (V v).one_mem, (finiteTensorTail K G s localSubgroups).one_mem⟩
  mul_mem' {x y} hx hy := ⟨fun v hv => by rw [map_mul]; exact (V v).mul_mem (hx.1 v hv) (hy.1 v hv),
    (finiteTensorTail K G s localSubgroups).mul_mem hx.2 hy.2⟩
  inv_mem' {x} hx := ⟨fun v hv => by rw [map_inv]; exact (V v).inv_mem (hx.1 v hv),
    (finiteTensorTail K G s localSubgroups).inv_mem hx.2⟩
  isOpen' := by
    let T := (finiteTensorTail K G s localSubgroups : Set Af)
    have h : {x : Af | (∀ v ∈ s, finiteTensorProjection K G v x ∈ V v) ∧ x ∈ T} =
        (⋂ v : s, (finiteTensorProjection K G v) ⁻¹' (V v : Set (PlaceGroupPoints K G (.inr v)))) ∩ T := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Subtype.forall, SetLike.mem_coe]
    change IsOpen {x : Af | (∀ v ∈ s, finiteTensorProjection K G v x ∈ V v) ∧ x ∈ T}
    rw [h]
    have hOpen : IsOpen (⋂ v : s,
        (finiteTensorProjection K G v) ⁻¹' (V v : Set (PlaceGroupPoints K G (.inr v)))) :=
      isOpen_iInter_of_finite fun v : s =>
        (V v).isOpen.preimage (finiteTensorProjection K G v).continuous
    exact hOpen.inter hTail.isOpen

private theorem mem_finiteSchwartzTensorLevel (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (V : ∀ v, OpenSubgroup (PlaceGroupPoints K G (.inr v))) (x : Af) :
    x ∈ finiteSchwartzTensorLevel K G s localSubgroups hTail V ↔
      (∀ v ∈ s, finiteTensorProjection K G v x ∈ V v) ∧ x ∈ finiteTensorTail K G s localSubgroups :=
  Iff.rfl

private theorem isCompact_finiteSchwartzTensorLevel (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (V : ∀ v, OpenSubgroup (PlaceGroupPoints K G (.inr v)))
    (hV : ∀ v ∈ s, IsCompact (V v : Set (PlaceGroupPoints K G (.inr v)))) :
    IsCompact (finiteSchwartzTensorLevel K G s localSubgroups hTail V : Set Af) := by
  obtain ⟨D, hD, hb⟩ := exists_compact_coordinate_bound K G s localSubgroups hU (fun v => V v) hV
  refine hD.of_isClosed_subset (finiteSchwartzTensorLevel K G s localSubgroups hTail V).isClosed ?_
  intro x hx
  obtain ⟨hV', hT⟩ := (mem_finiteSchwartzTensorLevel K G s localSubgroups hTail V x).mp hx
  exact hb x hT hV'

private theorem finiteSchwartzTensor_mem_biInvariant (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (V : ∀ v, OpenSubgroup (PlaceGroupPoints K G (.inr v)))
    (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v)))
    (hf : ∀ v ∈ s, f v ∈ TestFunction.biInvariant (V v).toSubgroup (V v).toSubgroup) :
    let J := (finiteSchwartzTensorLevel K G s localSubgroups hTail V).toSubgroup
    finiteSchwartzTensor K G s localSubgroups hTail hU f ∈ TestFunction.biInvariant J J := by
  let T := finiteTensorTail K G s localSubgroups
  let P (x : Af) := ∏ v ∈ s, f v (finiteTensorProjection K G v x)
  constructor
  · intro k x
    obtain ⟨hk, hT⟩ := (mem_finiteSchwartzTensorLevel K G s localSubgroups hTail V k).mp k.property
    have he : (k : Af) * x ∈ T ↔ x ∈ T :=
      ⟨fun h => by simpa only [inv_mul_cancel_left] using T.mul_mem (T.inv_mem hT) h,
        T.mul_mem hT⟩
    change (T : Set Af).indicator P ((k : Af) * x) = (T : Set Af).indicator P x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem (he.mpr hx), Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro v hv
      rw [map_mul]
      exact (hf v hv).1 ⟨_, hk v hv⟩ _
    · rw [Set.indicator_of_notMem (he.not.mpr hx), Set.indicator_of_notMem hx]
  · intro k x
    obtain ⟨hk, hT⟩ := (mem_finiteSchwartzTensorLevel K G s localSubgroups hTail V k).mp k.property
    have he : x * (k : Af) ∈ T ↔ x ∈ T :=
      ⟨fun h => by simpa only [mul_inv_cancel_right] using T.mul_mem h (T.inv_mem hT),
        fun h => T.mul_mem h hT⟩
    change (T : Set Af).indicator P (x * (k : Af)) = (T : Set Af).indicator P x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem (he.mpr hx), Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro v hv
      rw [map_mul]
      exact (hf v hv).2 ⟨_, hk v hv⟩ _
    · rw [Set.indicator_of_notMem (he.not.mpr hx), Set.indicator_of_notMem hx]

/-- With a clopen integral tail, compact full integral subgroup and compact
retained levels, each finite Schwartz tensor is bi-invariant at the constructed
compact open level whenever its retained factors are locally bi-invariant. -/
def AdelicFiniteSchwartzTensorStatement : Prop :=
  ∀ (hTail : IsClopen (finiteTensorTail K G s localSubgroups : Set Af))
    (hU : IsCompact {x : Af | ∀ v, finiteTensorProjection K G v x ∈ localSubgroups v})
    (V : ∀ v, OpenSubgroup (PlaceGroupPoints K G (.inr v))), (∀ v ∈ s, IsCompact (V v : Set (PlaceGroupPoints K G (.inr v)))) →
    let J : OpenSubgroup Af := finiteSchwartzTensorLevel K G s localSubgroups hTail V
    IsCompact (J : Set Af) ∧
    ∀ (f : ∀ v, SchwartzBruhat (PlaceGroupPoints K G (.inr v))),
      (∀ v ∈ s, f v ∈ TestFunction.biInvariant (V v).toSubgroup (V v).toSubgroup) →
      finiteSchwartzTensor K G s localSubgroups hTail hU f ∈ TestFunction.biInvariant J.toSubgroup J.toSubgroup

theorem adelicFiniteSchwartzTensor : AdelicFiniteSchwartzTensorStatement K G s localSubgroups := by
  intro hTail hU V hV J
  exact ⟨isCompact_finiteSchwartzTensorLevel K G s localSubgroups hTail hU V hV,
    finiteSchwartzTensor_mem_biInvariant K G s localSubgroups hTail hU V⟩

end Langlands.TraceFormula
