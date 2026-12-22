import Langlands.TraceFormula.Ordinary.OutsideLabel
import Langlands.Representation.Hecke.ProductLevelTensor
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityProof
import Langlands.Global.AdelicL2CommonLevel
import Langlands.GroupScheme.AffinePointTotallyDisconnected

/-! # Commutativity of the level algebra outside a finite set of places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral
open Langlands.Shimura Langlands.Shimura.LevelHecke

namespace Langlands.TraceFormula.Ordinary.OutsideAlgebra

open TwistedDiscrete

section

variable {B C D : Type*} [Group B] [Group C] [Group D]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [IsTopologicalGroup B] [IsTopologicalGroup C] [IsTopologicalGroup D]
    (K : CompactOpenLevel B) (M : CompactOpenLevel C) (N : CompactOpenLevel D)

theorem unit_coset {x : B} (hx : x ∈ K.subgroup) :
    (doubleCoset K x : LevelHeckeAlgebra ℂ K.subgroup) = 1 := by
  rw [← doubleCoset_one K]
  apply doubleCoset_eq_of_mk_eq
  exact (DoubleCoset.eq.mpr ⟨x, hx, 1, K.subgroup.one_mem, by simp⟩).symm

theorem commute_of_split (e : B ≃* C × D)
    (hK : K.subgroup.map e.toMonoidHom = M.subgroup.prod N.subgroup) (x y : B)
    (hm : Commute (doubleCoset M (e x).1 : LevelHeckeAlgebra ℂ M.subgroup)
      (doubleCoset M (e y).1))
    (hn : Commute (doubleCoset N (e x).2 : LevelHeckeAlgebra ℂ N.subgroup)
      (doubleCoset N (e y).2)) :
    Commute (doubleCoset K x : LevelHeckeAlgebra ℂ K.subgroup) (doubleCoset K y) := by
  have ht : Commute
      ((doubleCoset M (e x).1 : LevelHeckeAlgebra ℂ M.subgroup) ⊗ₜ[ℂ]
        (doubleCoset N (e x).2 : LevelHeckeAlgebra ℂ N.subgroup))
      (doubleCoset M (e y).1 ⊗ₜ[ℂ] doubleCoset N (e y).2) := by
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hm.eq, hn.eq]
  have h := ht.map (productTensorHomOfEquiv M.subgroup N.subgroup ℂ e hK)
  simpa only [productTensorHomOfEquiv_doubleCoset ℂ K M N e hK, Prod.mk.eta,
    MulEquiv.symm_apply_apply] using h

theorem algebra_comm_of_cosets
    (h : ∀ x y, Commute (doubleCoset K x : LevelHeckeAlgebra ℂ K.subgroup) (doubleCoset K y))
    (a b : LevelHeckeAlgebra ℂ K.subgroup) : a * b = b * a := by
  have hs (c : LevelHeckeAlgebra ℂ K.subgroup) : c ∈ Submodule.span ℂ
      (Set.range fun g : B => (doubleCoset K g : LevelHeckeAlgebra ℂ K.subgroup)) := by
    rw [span_doubleCoset]; trivial
  induction hs a using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    induction hs b using Submodule.span_induction with
    | mem b hb => obtain ⟨y, rfl⟩ := hb; exact (h x y).eq
    | zero => rw [mul_zero, zero_mul]
    | add _ _ _ _ hi hj => rw [mul_add, add_mul, hi, hj]
    | smul _ _ _ hi => rw [mul_smul_comm, smul_mul_assoc, hi]
  | zero => rw [mul_zero, zero_mul]
  | add _ _ _ _ hi hj => rw [mul_add, add_mul, hi, hj]
  | smul _ _ _ hi => rw [mul_smul_comm, smul_mul_assoc, hi]

end

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F)) (p : Langlands.Global.FinitePlace F)

local notation "Ap" => PlaceGroupPoints F G (Sum.inr p)

open Classical in
private theorem infinite_single (a : Ap) : infinite F G (ofPlace F G (.inr p) a) = 1 := by
  apply (InfiniteAdelicGroupPoints.completions F G).injective
  rw [map_one]
  funext w
  rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
  exact atPlace_ofPlace_of_ne F G (.inr p) (.inl w) (by simp) _

open Classical in
/-- The outside component left after removing the factor at `p`. -/
def rest (x : awayPoints F G V) : awayPoints F G (insert p V) := by
  refine ⟨(ofPlace F G (.inr p) (atPlace F G (.inr p) x.val))⁻¹ * x.val, ?_⟩
  rw [mem_awayPoints]
  refine ⟨by rw [map_mul, map_inv, infinite_single, x.property.1, inv_one, one_mul], ?_⟩
  intro q hq
  rw [map_mul, map_inv]
  by_cases h : q = p
  · subst q
    rw [atPlace_ofPlace_same, inv_mul_cancel]
  · rw [atPlace_ofPlace_of_ne _ _ _ _ (by simpa using h), inv_one, one_mul]
    exact x.property.2 _ ((Finset.mem_insert.mp hq).resolve_left h)

open Classical in
theorem rest_at_ne (x : awayPoints F G V) {q : Langlands.Global.FinitePlace F} (h : q ≠ p) :
    atPlace F G (.inr q) (rest V p x).val = atPlace F G (.inr q) x.val := by
  simp only [rest, map_mul, map_inv, atPlace_ofPlace_of_ne _ _ (.inr p) (.inr q)
    (by simpa using h), inv_one, one_mul]

open Classical in
/-- Isolate the local component at an outside place. -/
def split (hp : p ∉ V) : awayPoints F G V ≃* Ap × awayPoints F G (insert p V) where
  toFun x := (atPlace F G (.inr p) x.val, rest V p x)
  invFun z := ⟨ofPlace F G (.inr p) z.1 * z.2.val, by
    rw [mem_awayPoints]
    refine ⟨by rw [map_mul, infinite_single, z.2.property.1, one_mul], ?_⟩
    intro q hq
    have h : q ≠ p := fun e => hp (e ▸ hq)
    rw [map_mul, atPlace_ofPlace_of_ne _ _ _ _ (by simpa using h), one_mul]
    exact z.2.property.2 q (Finset.mem_insert_of_mem hq)⟩
  left_inv x := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv z := by
    have h : atPlace F G (.inr p) (ofPlace F G (.inr p) z.1 * z.2.val) = z.1 := by
      rw [map_mul, atPlace_ofPlace_same, z.2.property.2 p (Finset.mem_insert_self _ _), mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    simp only [rest, h, inv_mul_cancel_left]
  map_mul' x y := by
    refine Prod.ext (map_mul (atPlace F G (.inr p)) x.val y.val) (Subtype.ext ?_)
    change (rest V p (x * y)).val = (rest V p x).val * (rest V p y).val
    apply ext_atPlace F G
    rintro (w | q)
    · change atInfinitePlace F G w _ = atInfinitePlace F G w _
      rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite,
        map_mul (infinite F G), (rest V p (x * y)).property.1,
        (rest V p x).property.1, (rest V p y).property.1, one_mul]
    · rw [map_mul]
      by_cases h : q = p
      · subst q
        have h1 (z : awayPoints F G V) := (rest V p z).property.2 p (Finset.mem_insert_self _ _)
        rw [h1, h1, h1, one_mul]
      · rw [rest_at_ne _ _ _ h, rest_at_ne _ _ _ h, rest_at_ne _ _ _ h]
        exact map_mul _ _ _

/-- The given compact open level at one finite place. -/
def localLevel : CompactOpenLevel Ap := ⟨L.L p, L.compact p⟩

theorem mem_level (x : awayPoints F G V) :
    x ∈ (L.away V).subgroup ↔ ∀ q ∉ V, atPlace F G (.inr q) x.val ∈ L.L q := by
  constructor
  · intro hx
    have h := Subgroup.mem_map_of_mem (awayPoints F G V).subtype hx
    rw [L.away_eq] at h
    exact h.2.2
  · intro hx
    have h : x.val ∈ CanonicalSelectedTrace.outside (G := G) L.L V :=
      ⟨x.property.1, x.property.2, hx⟩
    rw [← L.away_eq] at h
    obtain ⟨y, hy, he⟩ := h
    exact (Subtype.ext he : y = x) ▸ hy

open Classical in
theorem split_level (hp : p ∉ V) :
    (L.away V).subgroup.map (split (G := G) V p hp).toMonoidHom =
      (localLevel L p).subgroup.prod (L.away (insert p V)).subgroup := by
  ext z
  obtain ⟨x, rfl⟩ := (split (G := G) V p hp).surjective z
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, mem_level]
  change _ ↔ atPlace F G (.inr p) x.val ∈ L.L p ∧ rest V p x ∈ (L.away (insert p V)).subgroup
  rw [mem_level]
  constructor
  · refine fun hx => ⟨hx p hp, ?_⟩
    intro q hq
    simp only [Finset.mem_insert, not_or] at hq
    rw [rest_at_ne V p x hq.1]
    exact hx q hq.2
  · rintro ⟨hx, hy⟩ q hq
    by_cases h : q = p
    · subst q
      exact hx
    · rw [← rest_at_ne V p x h]
      exact hy q (by simp [h, hq])

open Classical

/-- Local commutativity for the levels away from `V`. -/
def SphericalOff : Prop :=
  ∀ q ∉ V, ∀ a b : LevelHeckeAlgebra ℂ (localLevel L q).subgroup, a * b = b * a

theorem SphericalOff.mono {V W : Finset (Langlands.Global.FinitePlace F)}
    (h : SphericalOff L V) (hle : V ⊆ W) : SphericalOff L W :=
  fun q hq => h q (fun hv => hq (hle hv))

private theorem commute_of_support (hc : SphericalOff L V)
    (S : Finset (Langlands.Global.FinitePlace F)) (x y : awayPoints F G V)
    (hs : ∀ q ∉ S, q ∉ V → atPlace F G (.inr q) x.val ∈ L.L q ∧
        atPlace F G (.inr q) y.val ∈ L.L q) :
    Commute (doubleCoset (L.away V) x : LevelHeckeAlgebra ℂ (L.away V).subgroup)
      (doubleCoset (L.away V) y) := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
    have hx := (mem_level L V x).mpr (fun q hq => (hs q (by simp) hq).1)
    rw [unit_coset _ hx]
    exact Commute.one_left _
  | @insert q S _ ih =>
    by_cases hq : q ∈ V
    · apply ih V hc x y
      intro r hr hv
      have hn : r ≠ q := fun e => hv (e.symm ▸ hq)
      exact hs r (by simp [hn, hr]) hv
    · refine commute_of_split _ _ _ (split V q hq) (split_level L V q hq) x y
        (hc q hq _ _) ?_
      apply ih (insert q V) (SphericalOff.mono L hc (Finset.subset_insert _ _))
        (rest V q x) (rest V q y)
      intro r hr hv
      simp only [Finset.mem_insert, not_or] at hv
      rw [rest_at_ne V q x hv.1, rest_at_ne V q y hv.1]
      exact hs r (by simp [hv.1, hr]) hv.2

theorem commutative (hc : SphericalOff L V) :
    ∀ a b : LevelHeckeAlgebra ℂ (L.away V).subgroup, a * b = b * a := by
  apply algebra_comm_of_cosets
  intro x y
  let bad := Filter.eventually_cofinite.mp ((L.eventual x.val).and (L.eventual y.val))
  apply commute_of_support L V hc bad.toFinset
  intro q hq _
  exact of_not_not (fun h => hq (bad.mem_toFinset.mpr h))

theorem uniform :
    IsUniformlyIntegral F G (extendFinite F G fun q => (L.L q).toSubgroup) := by
  let B := CanonicalSelectedTrace.outside (G := G) L.L ∅
  let C := B.map (finite F G).toMonoidHom
  have hc : IsCompact (C : Set (FiniteAdelicGroupPoints F G)) :=
    (compact_outside L ∅).image (finite F G).continuous
  apply isUniformlyIntegral_of_le_finiteLocalImage hc
  intro q a ha
  let x := ofPlace F G (.inr q) a
  have hx : x ∈ B := by
    refine ⟨infinite_single _ _, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    intro r _
    dsimp only [x]
    by_cases h : r = q
    · subst r
      rw [atPlace_ofPlace_same]
      exact ha
    · rw [atPlace_ofPlace_of_ne _ _ _ _ (by simpa using h)]
      exact (L.L r).one_mem
  refine ⟨finite F G x, ⟨x, hx, rfl⟩, ?_⟩
  change atPlace F G (.inr q) (ofFinite F G (finite F G x)) = a
  rw [ofFinite_finite_of_atPlace_inl (fun w =>
    atPlace_ofPlace_of_ne F G (.inr q) (.inl w) (by simp) a)]
  exact atPlace_ofPlace_same _ _ _ _

open Langlands.Hecke

variable [LocallyOfFiniteType G.X.hom]

theorem exists_sphericalOff (hG : IsConnectedReductive G) :
    ∃ S, SphericalOff L S := by
  let : ∀ q : Langlands.Global.FinitePlace F,
      TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr q)) := fun q =>
    G.affinePoints_totallyDisconnectedSpace (CommAlgCat.of F (FiniteCompletion F q))
  have h := integralFamilyCornerCommutativity F G hG L.L L.compact (uniform L)
    L.eventual (fun _ => Measure.haar)
  let bad := Filter.eventually_cofinite.mp h
  refine ⟨bad.toFinset, ?_⟩
  intro q hq a b
  have hh := of_not_not (fun hn => hq (bad.mem_toFinset.mpr hn))
  apply LevelCorner.toCorner_injective Measure.haar (L.L q) (L.compact q)
  have hm := LevelCorner.toCorner_mul Measure.haar (L.L q) (L.compact q)
  exact (hm a b).trans ((hh _ _).trans (hm b a).symm)

end Langlands.TraceFormula.Ordinary.OutsideAlgebra
