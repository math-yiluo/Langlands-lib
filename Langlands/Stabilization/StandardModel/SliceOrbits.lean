import Langlands.Stabilization.StandardModel.SliceNormalizer

/-! Unfolding a transversal on a torus translate. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceNormalizer

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair TorsionCoset
  NormalizerOrbit CentralQuotientReduction ConnectedTransversal

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t u : ComplexGL n}
  {R X : Finset (ComplexGL n)}

theorem component (hs : s ∈ G) (P : BasedTorus (cent G s)) (ht : t ∈ coset s P.T) :
    t ∈ Component G s := by
  obtain ⟨a,ha,rfl⟩ := ht
  exact SigmaUnionReduction.same.mp (SigmaUnionReduction.right_mul hs (neutral_le_self _ (P.le ha)).1)

theorem inside (P : BasedTorus (cent G s)) (ht : t ∈ coset s P.T) :
    P.T ≤ neutral (cent G t) := by
  obtain ⟨a,ha,rfl⟩ := ht
  exact ComponentSlice.within P.chart P.le ha

theorem maximal (P : BasedTorus (cent G s)) (ht : t ∈ coset s P.T)
    (U : Subgroup (ComplexGL n)) (hl : P.T ≤ U) (hu : U ≤ neutral (cent G t))
    (hc : Nonempty (TorusChart U)) : U = P.T := by
  obtain ⟨a,ha,rfl⟩ := ht
  obtain ⟨c⟩ := hc
  refine P.maximal U hl (ComponentSlice.torus_neutral c ?_) ⟨c⟩
  intro x hx
  have h := neutral_le_self _ (hu hx)
  refine ⟨h.1,Subgroup.mem_centralizer_singleton_iff.mpr (mul_right_cancel (b := a) ?_)⟩
  rw [mul_assoc,Subgroup.mem_centralizer_singleton_iff.mp h.2,mul_assoc,
    WeylCoordinates.commutes c (hl ha) hx,mul_assoc]

theorem based (P : BasedTorus (cent G s)) (ht : t ∈ coset s P.T) :
    ∃ Q : BasedTorus (full G t), Q.T = P.T := by
  apply TorusChamber.based P.chart
  · rw [CommutingPair.connected]; exact inside P ht
  · rw [CommutingPair.connected]; exact maximal P ht

theorem conjugate (hr : Reductive G) (hs : s ∈ G) (P : BasedTorus (cent G s))
    (ht : t ∈ coset s P.T) (hu : u ∈ coset s P.T) (hf : IsOfFinOrder t)
    (h : u ∈ orbit G t) : u ∈ points (group G s P.T) t := by
  obtain ⟨a,ha,he⟩ := h
  have hc := carries_full (neutral_le_self G ha) t
  rw [he] at hc
  have ht' := CommutingPair.reductive hr (mem_group hs (component hs P ht)) hf
  have hu' := EllipticIndependence.reductive hc ht'
  obtain ⟨Q,hQ⟩ := based P ht
  obtain ⟨U,hU⟩ := based P hu
  let Q' := ConjugateTorus.base Q ht'.1 hc (ConjugateTorus.carries a Q.T)
  obtain ⟨b,hb,hb'⟩ := TorusTransport.conjugacy _ hu' Q' U 1 (full G u).one_mem
  rw [mul_one,hU] at hb'
  have hn : b*a ∈ Subgroup.normalizer (P.T : Set _) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    have h1 := (ConjugateTorus.carries a Q.T x).trans (hb' _)
    simp only [hQ,mul_inv_rev,mul_assoc] at h1 ⊢
    exact h1
  have hbg := InfiniteCenter.neutral_mono (show full G u ≤ G from inf_le_left) hb
  have hba : b*a*t*(b*a)⁻¹ = u := by
    calc
      _ = b*(a*t*a⁻¹)*b⁻¹ := by group
      _ = u := by
        rw [he,mul_inv_eq_iff_eq_mul]
        exact Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ hb).2
  exact ⟨⟨b*a,of_normalizes ((neutral G).mul_mem hbg ha) hn ht (by rwa [hba])⟩,hba⟩

def Slice (P : BasedTorus (cent G s)) (X : Finset (ComplexGL n)) : Prop :=
  ∀ t, t ∈ X ↔ t ∈ coset s P.T ∧ Relevant G t

theorem slice (hf : IsOfFinOrder s) (P : BasedTorus (cent G s)) : ∃ X, Slice P X := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  have h := slice_finite hk hp (PairDiagonal.changeBase (neutral_idem _).symm P)
  exact ⟨h.toFinset,fun _ => h.mem_toFinset⟩

theorem intersect (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (hX : Slice P X) (ht : t ∈ Component G s) (he : Relevant G t) :
    ∃ u ∈ X, u ∈ orbit G t := by
  obtain ⟨Q⟩ := MaximalTorus.exists_based (neutral (cent G t))
  have hm := mem_group hs ht
  obtain ⟨a,ha,_,hu⟩ := ComponentSlice.overlap hr hm hs ht (torsion hm he) hf Q
    (PairDiagonal.changeBase (neutral_idem _).symm P)
  exact ⟨_,(hX _).mpr ⟨hu,relevant_conj (neutral_le_self _ ha) he⟩,a,ha,rfl⟩

theorem multiplicity (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (hX : Slice P X) (ht : t ∈ X) :
    (X.filter fun u => orbit G u = orbit G t).card * componentOrder (full (group G s P.T) t) =
      componentOrder (group G s P.T) := by
  obtain ⟨ht,he⟩ := (hX t).mp ht
  have htf := torsion (mem_group hs (component hs P ht)) he
  let Y := X.filter fun u => orbit G u = orbit G t
  have hy : (Y : Set _) = points (group G s P.T) t := by
    ext u
    change u ∈ X.filter _ ↔ _
    rw [Finset.mem_filter,hX u]
    constructor
    · exact fun h => conjugate hr hs P ht h.1.1 htf (WeylTorusSum.meets h.2)
    · rintro ⟨a,rfl⟩
      exact ⟨⟨mem a.property ht,relevant_conj (neutral_le_self _ a.property.1) he⟩,
        ConnectedTransversal.same ⟨a.val,a.property.1,rfl⟩⟩
  have hn : ∀ x ∈ neutral (group G s P.T), x*t = t*x := by
    rw [identity hr hs hf P]
    exact fun _ hx => Subgroup.mem_centralizer_singleton_iff.mp (neutral_le_self _ (inside P ht hx)).2
  have h := cardinal hn
  rw [← hy,Nat.card_coe_set_eq,Set.ncard_coe_finset] at h
  exact h

theorem reindex (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (hX : Slice P X) (hR : Reps G s R) :
    WeylExchange.sum G 1 R = (componentOrder (group G s P.T) : ℝ)⁻¹ *
      ∑ t ∈ X, (componentOrder (full (group G s P.T) t) : ℝ) * WeylTorusSum.weight G 1 t := by
  apply WeylTorusSum.reindex hr G.one_mem hs hR _ _ _ (positive hr.1 hf P.chart P.le).ne' _
    (fun _ => multiplicity hr hs hf P hX)
  · exact fun t ht => ⟨component hs P ((hX t).mp ht).1,((hX t).mp ht).2⟩
  · exact fun t ht => intersect hr hs hf P hX (hR.1 t ht).1 (hR.1 t ht).2

end Langlands.Stabilization.StandardModel.SliceNormalizer
