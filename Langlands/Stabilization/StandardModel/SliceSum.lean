import Langlands.Stabilization.StandardModel.SliceOrbits

/-! Weyl expansion on the translated torus. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceNormalizer

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair TorsionCoset
  NormalizerOrbit CentralQuotientReduction WeylRestriction

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s t : ComplexGL n}
  {R X : Finset (ComplexGL n)}

def roots (G : Subgroup (ComplexGL n)) (D : WeylFibre A A) (t : ComplexGL n) :=
  let H := neutral (cent G t)
  let c := D.base.chart
  let v := (TorusChamber.chamber (neutral G) c).choose
  let h : Set.Finite {a | IsRoot H c a} := Set.finite_coe_iff.mp (TorusChamber.finite_roots H c)
  h.toFinset.filter fun a => 0 < ∑ i, (a i : ℝ) * v i

theorem section_one (G : Subgroup (ComplexGL n)) (t) : sectionAt G t 1 = (cent G t : Set _) := by
  ext x
  change (x ∈ full G t ∧ x ∈ Component G 1) ↔ x ∈ cent G t
  rw [WeylTorusSum.component]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨CommutingPair.le G t h,h.1⟩⟩

variable (P : BasedTorus (cent G s)) (D : WeylFibre (group G s P.T) (group G s P.T))

def centralBase (hD : D.base.T = P.T) (ht : t ∈ coset s P.T) : BasedTorus (cent G t) where
  T := D.base.T
  chart := D.base.chart
  le := by rw [hD]; exact inside P ht
  maximal := by rw [hD]; exact maximal P ht
  positive := roots G D t
  chamber := by
    have hl : neutral (cent G t) ≤ neutral G := (neutral_le_self _).trans inf_le_left
    refine ⟨_,fun a ha => (TorusChamber.chamber (neutral G) D.base.chart).choose_spec a
      (WeylRestriction.mono hl _ ha),?_⟩
    intro a
    simp only [roots,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]

def centralFibre (hD : D.base.T = P.T) (ht : t ∈ coset s P.T) : WeylFibre (cent G t) (cent G t) where
  base := centralBase P D hD ht
  W := {w : D.W // D.rep w ∈ full (group G s P.T) t}
  finite := by let _ := D.finite; infer_instance
  rep w := D.rep w.val
  mem w := ⟨⟨w.property.1.1,w.property.2⟩,(D.mem w.val).2⟩
  complete x hx hn := by
    change x ∈ Subgroup.normalizer (D.base.T : Set _) at hn
    have hm : x ∈ full (group G s P.T) t := by
      rw [stabilizer G ht,← hD]
      exact ⟨hx,hn⟩
    obtain ⟨w,hw,hu⟩ := D.complete x hm.1 hn
    have hl : D.base.T ≤ full (group G s P.T) t := by
      rw [stabilizer G ht]
      exact le_inf (by rw [hD]; exact (inside P ht).trans (neutral_le_self _))
        (by rw [hD]; exact Subgroup.le_normalizer)
    have hw' : D.rep w ∈ full (group G s P.T) t := by
      simpa [mul_assoc] using (full (group G s P.T) t).mul_mem hm (Subgroup.inv_mem _ (hl hw))
    exact ⟨⟨w,hw'⟩,hw,fun v hv => Subtype.ext (hu v.val hv)⟩
  action w := D.action w.val
  induced w := D.induced w.val

variable (hD : D.base.T = P.T) (ht : t ∈ coset s P.T)

include hD ht in
theorem size (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) :
    weylSize (centralFibre P D hD ht) = componentOrder (full (group G s P.T) t) := by
  let _ := D.finite
  have hc : neutral (full (group G s P.T) t) = D.base.T := by
    rw [hD]
    refine le_antisymm ((InfiniteCenter.neutral_mono inf_le_left).trans (identity hr hs hf P).le)
      (ComponentSlice.torus_neutral P.chart ?_)
    rw [stabilizer G ht]
    exact le_inf ((inside P ht).trans (neutral_le_self _)) Subgroup.le_normalizer
  have hn : full (group G s P.T) t ≤ Subgroup.normalizer (D.base.T : Set _) := by
    rw [hD,stabilizer G ht]; exact inf_le_right
  rw [count_eq (A := full (group G s P.T) t) D inf_le_left hn hc]
  exact Fintype.card_of_subtype _ (fun w => by simp)

include hD ht in
theorem contribution (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) (he : Relevant G t) :
    let _ := D.finite
    (componentOrder (full (group G s P.T) t) : ℝ) * WeylTorusSum.weight G 1 t =
      ∑ w ∈ Finset.univ with D.rep w ∈ full (group G s P.T) t,
        term (roots G D t) (D.action w) := by
  intro _
  have hm := mem_group hs (component hs P ht)
  have ht' := torsion hm he
  have hc := CommutingPair.reductive hr hm ht'
  have hu := union_section G t 1
  rw [section_one] at hu
  let F := centralFibre P D hD ht
  let E := PairDiagonal.change (CommutingPair.connected G t).symm F
  obtain ⟨_,D₀,_⟩ := WeylExchange.realize hc hu
  have heq := size_change (CommutingPair.connected G t).symm (red hr hm ht') F D₀
  rw [show weylSize F = _ from size P D hD ht hr hs hf] at heq
  have hn : (componentOrder (full (group G s P.T) t) : ℝ) ≠ 0 := by
    rw [stabilizer G ht]
    exact_mod_cast FiniteComponents.order_ne_zero (TorusNormalizer.algebraic
      (ComponentCentralizer.algebraic hr.1 t) P.chart.closed)
  rw [WeylTorusSum.weight,section_one,WeylExchange.average_eq hc hu E D₀,WeylRestriction.expand,
    ← mul_assoc (componentOrder (cent G t) : ℝ)⁻¹,← mul_inv,← Nat.cast_mul,← heq,
    ← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun w => D.rep w ∈ full (group G s P.T) t) (fun w => term (roots G D t) (D.action w))
  rw [Finset.subtype_univ] at h
  exact h

include hD in
theorem double_sum (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hX : Slice P X) (hR : Reps G s R) :
    let _ := D.finite
    WeylExchange.sum G 1 R = (componentOrder (group G s P.T) : ℝ)⁻¹ *
      ∑ w : D.W, ∑ t ∈ X with D.rep w ∈ full (group G s P.T) t,
        term (roots G D t) (D.action w) := by
  intro _
  rw [reindex hr hs hf P hX hR]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := X)]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨ht,he⟩ := (hX t).mp ht
  rw [contribution P D hD ht hr hs hf he,Finset.sum_filter]

end Langlands.Stabilization.StandardModel.SliceNormalizer
