import Langlands.Stabilization.StandardModel.ConjugateTorus

/-! Normalizer orbits of points on a torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.NormalizerOrbit

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair SigmaUnionReduction
  WeylRestriction TorusNormalizer CentralQuotientReduction InfiniteCenter

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {t u : ComplexGL n}

def points (A : Subgroup (ComplexGL n)) (t : ComplexGL n) : Set (ComplexGL n) :=
  {x | ∃ a : A, a.val*t*a.val⁻¹ = x}

theorem cardinal (ht : ∀ x ∈ neutral A, x*t = t*x) :
    Nat.card (points A t) * componentOrder (full A t) = componentOrder A := by
  choose f hf using fun x : points A t => x.property
  have h (a : A) : ∃! i, (f i).val*t*(f i).val⁻¹ ∈
      ConnectedTransversal.orbit A (a.val*t*a.val⁻¹) := by
    let j : points A t := ⟨_,a,rfl⟩
    refine ⟨j,?_,?_⟩
    · dsimp only
      rw [hf]
      exact ConnectedTransversal.self A _
    intro i hi
    obtain ⟨b,hb,he⟩ := hi
    rw [hf] at he
    have hm := WeylIndependence.conj_mem (A.inv_mem a.property) hb
    have hc := ht _ hm
    simp only [inv_inv] at hc
    apply Subtype.ext
    change i.val = a.val*t*a.val⁻¹
    calc
      _ = a.val*((a.val⁻¹*b*a.val)*t)*(a.val⁻¹*b*a.val)⁻¹*a.val⁻¹ := by rw [← he]; group
      _ = _ := by rw [hc]; group
  have he : cent A t = neutral A := PairDiagonal.cent_eq.mpr fun x hx => (ht x hx).symm
  have ho : componentOrder (cent A t) = 1 := by
    rw [he,OrbitCount.order,neutral_idem,Subgroup.relIndex_self]
  simpa only [ho,mul_one] using OrbitCount.count f h

theorem neutral_N (hr : Reductive G) (P : BasedTorus G) : neutral (N (neutral G) P.T) = P.T := by
  have hle : P.T ≤ N (neutral G) P.T := le_inf P.le Subgroup.le_normalizer
  refine le_antisymm ?_ (ComponentSlice.torus_neutral P.chart hle)
  rw [← neutral_idem (N (neutral G) P.T)]
  exact (neutral_mono (le_inf ((neutral_le_self _).trans inf_le_left)
    (TorusNormalizer.central _ P.chart))).trans (TorusFamily.central hr P)

theorem count_eq (D : WeylFibre G G) (hA : A ≤ G)
    (hN : A ≤ Subgroup.normalizer (D.base.T : Set _)) (hc : neutral A = D.base.T) :
    componentOrder A = count D A := by
  let _ := D.finite
  let I := {w : D.W // D.rep w ∈ A}
  let a (i : I) : A := ⟨D.rep i.val,i.property⟩
  let f (i : I) := OrbitCount.projection A (a i)
  have he (i : I) (x : A) : f i = OrbitCount.projection A x ↔ (D.rep i.val)⁻¹*x.val ∈ D.base.T := by
    rw [← hc]
    change OrbitCount.projection A (a i) = OrbitCount.projection A x ↔ ((a i)⁻¹*x).val ∈ neutral A
    rw [← OrbitCount.mem,map_mul,map_inv,inv_mul_eq_one]
  have hi : Function.Injective f := by
    intro i j h
    have hm := D.complete _ (hA j.property) (hN j.property)
    exact Subtype.ext (hm.unique ((he i (a j)).mp h) (by simp))
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective (s := Subgroup.connectedComponentOfOne A) w
    obtain ⟨i,hi,_⟩ := D.complete _ (hA x.property) (hN x.property)
    have hm : D.rep i ∈ A := by
      have hl : D.base.T ≤ A := hc ▸ neutral_le_self A
      simpa [mul_assoc] using A.mul_mem x.property (A.inv_mem (hl hi))
    exact ⟨⟨i,hm⟩,(he _ x).mpr hi⟩
  have h := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  change Nat.card (OrbitCount.Components A) = _
  rw [← h,Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun _ => by simp)

theorem regular_count (hr : Reductive G) (D : WeylFibre G G) (ht : t ∈ D.base.T) :
    Nat.card (points (N (neutral G) D.base.T) t) * count D (cent G t) = count D (neutral G) := by
  let A := N (neutral G) D.base.T
  have hc : neutral A = D.base.T := neutral_N hr D.base
  have hn : ∀ x ∈ neutral A, x*t = t*x := by
    rw [hc]
    exact fun _ hx => WeylCoordinates.commutes D.base.chart hx ht
  have he : neutral (full A t) = D.base.T := by
    rw [CommutingPair.connected,PairDiagonal.cent_eq.mpr (fun x hx => (hn x hx).symm),
      neutral_idem,hc]
  have hA : A ≤ G := inf_le_left.trans (neutral_le_self G)
  have h := cardinal hn
  rw [count_eq D hA inf_le_right hc,count_eq (A := full A t) D (inf_le_left.trans hA)
    (inf_le_left.trans inf_le_right) he] at h
  have e (V : Subgroup (ComplexGL n)) :
      count D (N V D.base.T) = count D V := by
    unfold count
    congr 1
    exact Finset.filter_congr fun w _ => and_iff_left (D.mem w).2
  rw [show full A t = N (cent G t) D.base.T by simp only [A,N,full,cent,inf_right_comm],e] at h
  exact h.trans (e _)

theorem conjugate (hr : Reductive G) (P : BasedTorus G) (ht : t ∈ P.T)
    (hu : u ∈ P.T) (hf : IsOfFinOrder t) (h : u ∈ ConnectedTransversal.orbit G t) :
    u ∈ points (N (neutral G) P.T) t := by
  obtain ⟨a,ha,he⟩ := h
  have hc := carries_full (neutral_le_self G ha) t
  rw [he] at hc
  have ht' := CommutingPair.reductive hr (neutral_le_self _ (P.le ht)) hf
  have hu' := EllipticIndependence.reductive hc ht'
  let Q := base P (show full G t ≤ G from inf_le_left) (contains P ht)
  let Q' := ConjugateTorus.base Q ht'.1 hc (ConjugateTorus.carries a Q.T)
  let R := base P (show full G u ≤ G from inf_le_left) (contains P hu)
  obtain ⟨b,hb,hb'⟩ := TorusTransport.conjugacy _ hu' Q' R 1 (full G u).one_mem
  rw [mul_one] at hb'
  have hn : b*a ∈ Subgroup.normalizer (P.T : Set _) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    have h1 := (ConjugateTorus.carries a Q.T x).trans (hb' _)
    simp only [mul_inv_rev,mul_assoc] at h1 ⊢
    exact h1
  have hbg := neutral_mono (show full G u ≤ G from inf_le_left) hb
  refine ⟨⟨b*a,(neutral G).mul_mem hbg ha,hn⟩,?_⟩
  change b*a*t*(b*a)⁻¹ = u
  calc
    _ = b*(a*t*a⁻¹)*b⁻¹ := by group
    _ = u := by
      rw [he,mul_inv_eq_iff_eq_mul]
      exact Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ hb).2

end Langlands.Stabilization.StandardModel.NormalizerOrbit
