import Langlands.Stabilization.StandardModel.PairSum

/-! The terms with unchanged identity component in the commuting-pair sums. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.PairDiagonal

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction CommutingPair
  InnerComponent ConnectedTransversal

variable {n : ℕ} {G H : Subgroup (ComplexGL n)} {r s : ComplexGL n} {S : Set (ComplexGL n)}

theorem finite_center (ha : Algebraic G) (hr : r ∈ G) (hf : Finite (FixedCenter.fixed G r)) :
    Finite (EllipticLift.Z G) := by
  let A := EllipticLift.Z G
  let _ := FiniteComponents.finite ha
  let f (x : A) := OrbitCount.projection G ⟨x.val,x.property.1⟩
  by_contra hn
  have : Infinite A := ⟨hn⟩
  apply (InfiniteCenter.ratios f Subtype.val Subtype.val_injective ?_).not_finite hf
  intro x y h
  have hz := A.mul_mem (A.inv_mem x.property) y.property
  have hm : x.val⁻¹*y.val ∈ neutral G := by
    let a : G := ⟨x.val,x.property.1⟩
    let b : G := ⟨y.val,y.property.1⟩
    apply (OrbitCount.mem (a⁻¹*b)).mp
    change OrbitCount.projection G a = OrbitCount.projection G b at h
    rw [map_mul,map_inv,h,inv_mul_cancel]
  exact ⟨⟨hm,Subgroup.mem_centralizer_iff.mpr fun z h =>
    Subgroup.mem_centralizer_iff.mp hz.2 z (neutral_le_self G h)⟩,
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hz.2 r hr).symm⟩

theorem one_mem (ha : Algebraic G) (hr : r ∈ G) (hf : Finite (FixedCenter.fixed G r))
    (D : Enumeration G 1 r) : 1 ∈ D.first := by
  have h : Relevant G 1 := by
    have he : full G 1 = G := by ext; simp [full,Subgroup.mem_centralizer_singleton_iff]
    unfold Relevant
    rw [he]
    exact finite_center ha hr hf
  obtain ⟨z,⟨hz,a,_,he⟩,_⟩ := D.outer.2 1 (by simp [Component]) h
  rwa [← he,mul_one,mul_inv_cancel] at hz

theorem cent_eq : cent G s = neutral G ↔ Commutes G s := by
  rw [cent,inf_eq_left]
  exact ⟨fun h _ hx => (Subgroup.mem_centralizer_singleton_iff.mp (h hx)).symm,
    fun h _ hx => Subgroup.mem_centralizer_singleton_iff.mpr (h _ hx).symm⟩

theorem neutral_eq (h : Commutes G s) : neutral (full G s) = neutral G := by
  rw [CommutingPair.connected,cent_eq.mpr h,CentralQuotientReduction.neutral_idem]

theorem section_eq (h : Commutes G s) (hr : r ∈ G) (he : s*r = r*s) :
    sectionAt G s r = Component G r := by
  ext x
  refine ⟨And.right,fun hx => ⟨⟨mem_group hr hx,?_⟩,hx⟩⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  have hm := h (x*r⁻¹) hx
  rw [← mul_assoc,mul_assoc x,← (show Commute s r from he).inv_right.eq,← mul_assoc x] at hm
  exact (mul_right_cancel hm).symm

theorem empty (h : Commutes G s) (he : s*r ≠ r*s) : sectionAt G s r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,hm⟩
  have ht : Commute s x := (Subgroup.mem_centralizer_singleton_iff.mp hx.2).symm
  have h' := h (x*r⁻¹) hm
  rw [← mul_assoc,ht.eq,mul_assoc,mul_assoc,mul_right_inj] at h'
  apply he
  simpa only [inv_inv] using (show Commute s r⁻¹ from h').inv_right.eq

def changeBase (h : neutral H = neutral G) (P : BasedTorus H) : BasedTorus G where
  T := P.T
  chart := P.chart
  le := h ▸ P.le
  maximal := by rw [← h]; exact P.maximal
  positive := P.positive
  chamber := by rw [← h]; exact P.chamber

def change (h : neutral H = neutral G) (D : WeylFibre H S) : WeylFibre G S where
  base := changeBase h D.base
  W := D.W
  finite := D.finite
  rep := D.rep
  mem := D.mem
  complete := D.complete
  action := D.action
  induced := D.induced

theorem union_component (hr : r ∈ G) : ComponentUnion G (Component G r) :=
  ⟨fun _ hm => mem_group hr hm,fun _ h => (SigmaUnionReduction.same.mpr h).subset⟩

theorem transfer (h : neutral H = neutral G) (hg : Reductive G) (hr : r ∈ G)
    (D : WeylFibre H (Component G r)) (D₀ : WeylFibre H (neutral H))
    {T} (ht : EllReps H (Component G r) T) (F : WeylFibre G (Component G r)) {R}
    (hR : EllReps G (Component G r) R) :
    unionWeight D D₀ - eWeight constants H T = iWeight F - eWeight constants G R := by
  have hw := (WeylIndependence.independent TorusTransport.conjugacy hg (union_component hr)
    (change h D) F).2
  have hs : weylSize D = weylSize D₀ := by
    have h' : ∃ D' : WeylFibre G (neutral G), weylSize D' = weylSize D₀ := by
      have he : ∀ S, S = (neutral G : Set _) → ∀ E : WeylFibre G S,
          ∃ E' : WeylFibre G (neutral G), weylSize E' = weylSize E := by
        rintro _ rfl E
        exact ⟨E,rfl⟩
      exact he _ (by rw [h]) (change h D₀)
    obtain ⟨D',he⟩ := h'
    exact (size_component TorusTransport.conjugacy hg hr (change h D) D').trans he
  have hn : (weylSize D₀ : ℝ) ≠ 0 := by
    obtain ⟨w,_,_⟩ := D₀.complete 1 (neutral H).one_mem (Subgroup.one_mem _)
    let _ := D₀.finite
    have : Nonempty D₀.W := ⟨w⟩
    exact_mod_cast (Fintype.card_ne_zero (α := D₀.W))
  have ht' : EllReps G (Component G r) T := by
    unfold EllReps Elliptic cent at ht ⊢
    rw [h] at ht
    exact ht
  have he : eWeight constants H T = eWeight constants G T := by
    exact Finset.sum_congr rfl fun t _ =>
      congrArg OrbitCount.term (show cent H t = cent G t by rw [cent,cent,h])
  rw [unionWeight,hs,div_self hn,one_mul,he,
    EllipticIndependence.independent support ComponentTransversal.quotient ht' hR]
  exact congrArg (· - eWeight constants G R) hw

end Langlands.Stabilization.StandardModel.PairDiagonal
