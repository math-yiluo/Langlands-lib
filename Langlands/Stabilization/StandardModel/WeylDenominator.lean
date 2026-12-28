import Langlands.Stabilization.StandardModel.WeylRestriction

/-! The component factor in a Weyl sum on a centralizer. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylRestriction

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction CommutingPair

variable {n : ℕ} {G H : Subgroup (ComplexGL n)} {s r : ComplexGL n} {S : Set (ComplexGL n)}

theorem full_size (hr : Reductive H) (D : WeylFibre H H) (E : WeylFibre H (neutral H)) :
    weylSize D = componentOrder H * weylSize E := by
  let _ := D.finite
  let _ := FiniteComponents.finite hr.1
  let _ := Fintype.ofFinite (OrbitCount.Components H)
  let f (w : D.W) := OrbitCount.projection H ⟨D.rep w,(D.mem w).1⟩
  have hf (i : OrbitCount.Components H) :
      (Finset.univ.filter fun w => f w = i).card = weylSize E := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective (s := Subgroup.connectedComponentOfOne H) i
    have he (w) : f w = QuotientGroup.mk x ↔ Component H (D.rep w) = Component H x.val := by
      rw [same]
      let y : H := ⟨D.rep w,(D.mem w).1⟩
      change OrbitCount.projection H y = OrbitCount.projection H x ↔
        (y*x⁻¹).val ∈ neutral H
      rw [← OrbitCount.mem,map_mul,map_inv,mul_inv_eq_one]
    have hc := size_component TorusTransport.conjugacy hr x.property
      (restrict (full_union H) D x.property) E
    refine Eq.trans ?_ hc
    exact (Fintype.card_of_subtype _ (fun w => by simp only [Finset.mem_filter,
      Finset.mem_univ,true_and,he])).symm
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have he : Fintype.card (OrbitCount.Components H) = componentOrder H :=
    (Nat.card_eq_fintype_card (α := OrbitCount.Components H)).symm
  change Fintype.card D.W = _
  simpa only [Finset.card_univ,hf,Finset.sum_const,smul_eq_mul,he] using h

theorem size_change (h : neutral H = neutral G) (hr : Reductive H) (D : WeylFibre H H)
    (D₀ : WeylFibre G (neutral G)) :
    weylSize D = componentOrder H * weylSize D₀ := by
  have aux (S : Set (ComplexGL n)) (hs : S = (neutral H : Set _)) (E : WeylFibre H S) :
      weylSize D = componentOrder H * weylSize E := by
    subst S
    exact full_size hr D E
  exact aux _ (by rw [h]) (PairDiagonal.change h.symm D₀)

def count (D : WeylFibre G G) (S : Set (ComplexGL n)) :=
  let _ := D.finite
  (Finset.univ.filter fun w => D.rep w ∈ S).card

theorem size_fibre (D : WeylFibre G G) (h : H ≤ G) (hl : D.base.T ≤ H)
    (hS : ComponentUnion H S) : weylSize (fibre D h hl hS) = count D S := by
  let _ := D.finite
  exact Fintype.card_of_subtype _ (fun w => by simp)

theorem denominator (hr : Reductive G) (D : WeylFibre G G) (hs : s ∈ D.base.T)
    (hf : IsOfFinOrder s) (D₀ : WeylFibre (full G s) (neutral (full G s))) :
    componentOrder (cent G s) * weylSize D₀ = count D (cent G s) := by
  have hm := neutral_le_self _ (D.base.le hs)
  have ha := ComponentCentralizer.algebraic hr.1 s
  have hc : Reductive (cent G s) := by
    apply reductive_of_neutral ha
    rw [← CommutingPair.connected]
    exact TorusCentralizer.neutral_reductive (CommutingPair.reductive hr hm hf)
  have hl : D.base.T ≤ cent G s := fun _ h => ⟨D.base.le h,(contains D.base hs h).2⟩
  have le' : cent G s ≤ G := inf_le_left.trans (neutral_le_self G)
  rw [← size_fibre D le' hl (full_union (cent G s))]
  exact (size_change (CommutingPair.connected G s).symm hc _ D₀).symm

def term {d : ℕ} (P : Finset (Fin d → ℤ)) (w : Matrix (Fin d) (Fin d) ℤ) : ℝ :=
  if (w - 1).det ≠ 0 then (rootSign P w : ℝ) * ((w - 1).det.natAbs : ℝ)⁻¹ else 0

theorem expand (D : WeylFibre H S) (D₀ : WeylFibre H (neutral H)) :
    let _ := D.finite
    unionWeight D D₀ = (weylSize D₀ : ℝ)⁻¹ * ∑ w, term D.base.positive (D.action w) := by
  let _ := D.finite
  have h : iWeight D = (weylSize D : ℝ)⁻¹ * ∑ w, term D.base.positive (D.action w) := by
    simp [iWeight,weylWeight,weylSize,term,Finset.sum_filter]
    left
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (D.action i - 1).det = 0 <;> simp [hi]
  rw [unionWeight,h]
  by_cases hz : weylSize D = 0
  · have : IsEmpty D.W := Fintype.card_eq_zero_iff.mp hz
    simp
  have hn : (weylSize D : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [div_eq_mul_inv,mul_comm _ (weylSize D₀ : ℝ)⁻¹,mul_assoc,← mul_assoc _ _ (∑ w,
    term D.base.positive (D.action w)),mul_inv_cancel₀ hn,one_mul]

theorem contribution (hr : Reductive G) (D : WeylFibre G G) (z)
    (hf : IsOfFinOrder (D.base.chart.coord z).val) (r) :
    let _ := D.finite
    let t := (D.base.chart.coord z).val
    (componentOrder (cent G t) : ℝ)⁻¹ * WeylExchange.average (full G t) (sectionAt G t r) =
      (count D (cent G t) : ℝ)⁻¹ * ∑ w ∈ Finset.univ with D.rep w ∈ sectionAt G t r,
        term (D.base.positive.filter fun α => torusCharacter α z = 1) (D.action w) := by
  intro _ t
  have ht : t ∈ D.base.T := (D.base.chart.coord z).property
  have hc := CommutingPair.reductive hr (neutral_le_self _ (D.base.le ht)) hf
  have hS := union_section G t r
  let F := fibre D (show full G t ≤ G from inf_le_left) (contains D.base ht) hS
  obtain ⟨_,D₀,_⟩ := WeylExchange.realize hc hS
  rw [WeylExchange.average_eq hc hS F D₀,expand,← mul_assoc,← mul_inv,← Nat.cast_mul,
    denominator hr D ht hf]
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun w => D.rep w ∈ sectionAt G t r)
    (fun w => term (D.base.positive.filter fun α => torusCharacter α z = 1) (D.action w))
  rw [Finset.subtype_univ] at h
  have he : F.base.positive = D.base.positive.filter (fun α => torusCharacter α z = 1) :=
    positive hr.1 D.base z
  rw [he]
  exact congrArg (_ * ·) h

end Langlands.Stabilization.StandardModel.WeylRestriction
