import Langlands.Stabilization.StandardModel.RegularSlice

/-! Lifting classes in the Weyl group centralizing a component representative. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceProjection

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair CentralQuotientReduction
  TorsionCoset TorusNormalizer

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {s x y u : ComplexGL n}

theorem identity (hr : Reductive G) (Q : BasedTorus G) : neutral (N G Q.T) = Q.T := by
  have hl : Q.T ≤ N G Q.T := le_inf (Q.le.trans (neutral_le_self _)) Subgroup.le_normalizer
  refine le_antisymm ?_ (ComponentSlice.torus_neutral Q.chart hl)
  rw [← neutral_idem (N G Q.T)]
  exact (InfiniteCenter.neutral_mono (le_inf ((neutral_le_self _).trans inf_le_left)
    (TorusNormalizer.central G Q.chart))).trans (MaximalTorus.centralizer hr Q.chart Q.le Q.maximal)

theorem red (hr : Reductive G) (Q : BasedTorus G) : Reductive (N G Q.T) := by
  apply reductive_of_neutral (TorusNormalizer.algebraic hr.1 Q.chart.closed)
  have he : TorusCentralizer.C G Q.T = Q.T := by
    refine le_antisymm (MaximalTorus.centralizer hr Q.chart Q.le Q.maximal)
      (ComponentSlice.torus_neutral Q.chart ?_)
    exact fun _ hx => ⟨neutral_le_self _ (Q.le hx),Subgroup.mem_centralizer_iff.mpr fun _ hy =>
      WeylCoordinates.commutes Q.chart hy hx⟩
  rw [identity hr Q,← he]
  exact TorusCentralizer.reductive hr Q.chart Q.le

theorem fixed_translate (c : TorusChart T) (hu : u ∈ coset s T) : full T u = full T s := by
  obtain ⟨a,ha,rfl⟩ := hu
  ext z
  simp only [full,Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff]
  apply and_congr_right
  intro hz
  rw [mul_assoc,WeylCoordinates.commutes c ha hz,← mul_assoc,← mul_assoc,mul_left_inj]

theorem fixed_normalizer (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
    (hx : x ∈ N G Q.T) (he : x*s*x⁻¹ ∈ coset s Q.T) : x ∈ Subgroup.normalizer (P.T : Set _) := by
  have h := EllipticIndependence.carries_neutral (carries_full hx s)
  have hc (t) : neutral (full (N G Q.T) t) = neutral (full Q.T t) := by
    rw [CommutingPair.connected,cent,identity hr Q]; rfl
  rw [hc,hc,fixed_translate Q.chart he,RegularSlice.fixed hr hs hf P Q hl] at h
  exact Subgroup.mem_normalizer_iff.mpr h

theorem correct (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
    (hu : u ∈ coset s Q.T) (huf : IsOfFinOrder u) : ∃ a ∈ Q.T, a*u*a⁻¹ ∈ coset s P.T := by
  let B := N G Q.T
  have hn : neutral B = Q.T := identity hr Q
  have hA : neutral (cent B s) = P.T := by
    rw [cent,hn]; exact RegularSlice.fixed hr hs hf P Q hl
  have ht : s ∈ B := by
    refine ⟨hs, ?_⟩
    rw [← RegularSlice.unique hr hs hf P Q hl]
    exact RegularSlice.normalizes hs (P.le.trans (neutral_le_self _))
  have hc : u ∈ Component B s := by
    obtain ⟨a,ha,rfl⟩ := hu
    exact SigmaUnionReduction.same.mp (SigmaUnionReduction.right_mul ht (hn.ge ha))
  obtain ⟨U⟩ := MaximalTorus.exists_based (neutral (cent B u))
  obtain ⟨V,hV⟩ := MaximalTorus.exists_over P.chart
    (show P.T ≤ neutral (neutral (cent B s)) by rw [neutral_idem,hA])
  have he : V.T = P.T := le_antisymm (by rw [← hA]; exact V.le.trans (neutral_le_self _)) hV
  obtain ⟨a,ha,_,h⟩ := ComponentSlice.overlap (red hr Q) (mem_group ht hc) ht hc huf hf U V
  rw [he] at h
  exact ⟨a,hn.le ha,h⟩

theorem lift (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
    (hx : x ∈ N (neutral G) Q.T) (he : x*s*x⁻¹ ∈ coset s Q.T) :
    ∃ y ∈ SliceNormalizer.group G s P.T, y⁻¹*x ∈ Q.T := by
  have hxf : IsOfFinOrder (x*s*x⁻¹) := by
    obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [conj_pow,hp]; simp⟩
  obtain ⟨a,ha,hm⟩ := correct hr hs hf P Q hl he hxf
  let y := a*x
  have hy : y ∈ neutral G := (neutral G).mul_mem (Q.le ha) hx.1
  have hn : y ∈ Subgroup.normalizer (Q.T : Set _) := Subgroup.mul_mem _ (Subgroup.le_normalizer ha) hx.2
  have ht : y*s*y⁻¹ ∈ coset s P.T := by simpa [y,mul_assoc] using hm
  have ht' : y*s*y⁻¹ ∈ coset s Q.T := by
    obtain ⟨b,hb,hb'⟩ := ht
    exact ⟨b,hl hb,hb'⟩
  have hN := fixed_normalizer hr hs hf P Q hl ⟨neutral_le_self _ hy,hn⟩ ht'
  refine ⟨y,SliceNormalizer.of_normalizes hy hN (SliceNormalizer.self _ _) ht,?_⟩
  apply (Subgroup.mem_normalizer_iff.mp hn _).mpr
  simpa [y,mul_assoc] using Q.T.inv_mem ha

theorem image (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
    (hx : x ∈ N (neutral G) Q.T) :
    x*s*x⁻¹ ∈ coset s Q.T ↔ ∃ y ∈ SliceNormalizer.group G s P.T, y⁻¹*x ∈ Q.T := by
  refine ⟨lift hr hs hf P Q hl hx,?_⟩
  rintro ⟨y,hy,he⟩
  have hN := RegularSlice.inclusion hr hs hf P Q hl hy
  have ht := SliceNormalizer.mem hy (SliceNormalizer.self P.T s)
  have he' : x*y⁻¹ ∈ Q.T := by simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hN.2 _).mp he
  have hs' : s ∈ Subgroup.normalizer (Q.T : Set _) := by
    rw [← RegularSlice.unique hr hs hf P Q hl]
    exact RegularSlice.normalizes hs (P.le.trans (neutral_le_self _))
  obtain ⟨a,ha,h⟩ := ht
  have hb : s⁻¹*(x*y⁻¹)*s ∈ Q.T := (Subgroup.mem_normalizer_iff.mp hs' _).mpr
    (by simpa [mul_assoc] using he')
  refine ⟨_,Q.T.mul_mem (Q.T.mul_mem hb (hl ha)) (Q.T.inv_mem he'),?_⟩
  calc
    _ = (x*y⁻¹)*(s*a)*(x*y⁻¹)⁻¹ := by group
    _ = _ := by rw [h]; group

end Langlands.Stabilization.StandardModel.SliceProjection
