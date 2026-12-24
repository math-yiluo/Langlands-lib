import Langlands.Stabilization.Vanishing.CanonicalProduct
import Mathlib.Algebra.BigOperators.Fin

/-! # Expanding the canonical factor on a finite set of places -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {R : Realization d} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
  {T : TransferSetup R ζ} {D : TransferData T} {C : ZCover S}
  {V O : Finset (Place F)}

namespace CanonicalData

variable (A : CanonicalData C D)

theorem exists_complete (V E : Finset (Place F)) : ∃ O, A.Complete V O ∧ E ⊆ V ∪ O := by
  let B := {v | A.compactI v = 1 ∧ A.absolute v = 1 ∧ ∀ k, A.baseTerms v k = 1}
  have h : Bᶜ.Finite := A.finite
  refine ⟨(E ∪ h.toFinset) \ V, ⟨Finset.disjoint_left.mpr
    (fun _ hv ho => (Finset.mem_sdiff.mp ho).2 hv), ?_⟩, ?_⟩
  · intro v hv
    change v ∈ B
    by_contra hn
    apply hv
    by_cases hi : v ∈ V
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ (h.mem_toFinset.mpr hn), hi⟩)
  · intro v hv
    by_cases hi : v ∈ V
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv, hi⟩)

omit [NumberField F] in
private theorem split_global (h : Disjoint V O) (f : Place F → ℂˣ)
    (hf : ∀ v ∉ V ∪ O, f v = 1) :
    (∏ i : V, f i.val) * (∏ o : O, f o.val) = ∏ᶠ v, f v := by
  rw [Finset.prod_coe_sort, Finset.prod_coe_sort, ← Finset.prod_union h]
  exact (finprod_eq_prod_of_mulSupport_subset f (fun v hv => by
    by_contra hn
    exact hv (hf v hn))).symm

variable (x : ∀ i : V, T.Pair i.val)

theorem rational_product (h : A.Complete V O) : (A.product O x).Rational := by
  intro k
  exact (split_global h.1 (fun v => A.baseTerms v k)
    (fun v hv => (h.2 v hv).2.2 k)).trans (A.rational k)

theorem base_product (hV : S.IsAdmissible V) (h : A.Complete V O) :
    (∏ i : V, D.value i.val (A.base.atPlace i.val)) =
      (A.product O x).d⁻¹ * (∏ o, (A.product O x).compact o)⁻¹ := by
  let f := fun v => D.value v (A.base.atPlace v)
  have hc (v : Place F) (hv : v ∉ V) :
      f v = A.compactI v * A.baseTerms v 1 * A.absolute v * A.baseTerms v 2 := by
    have hr : v ∉ S.ramified := fun e => hv (hV e)
    exact (A.normalized.unramified v hr).trans (A.compact v hr)
  have hf : ∀ v ∉ V ∪ O, f v = 1 := by
    intro v hv
    obtain ⟨hi, ha, ht⟩ := h.2 v hv
    rw [hc v (fun e => hv (Finset.mem_union_left _ e)), hi, ha, ht, ht]
    simp
  have he : (∏ o : O, f o.val) = ∏ o, (A.product O x).compact o :=
    Finset.prod_congr rfl fun o _ => hc _ (Finset.disjoint_right.mp h.1 o.property)
  have hb := (split_global h.1 f hf).trans A.normalized.base
  rw [he] at hb
  exact eq_mul_inv_of_mul_eq hb

theorem local_modified (a : V → ℂˣ) (i : V) :
    a i * D.value i.val (x i) =
      ((∏ k, A.numerator x a i k / A.baseTerms i.val k) *
        A.pieces.inv i.val (A.lift i.val (x i)) (A.lift i.val (A.base.atPlace i.val))) *
        D.value i.val (A.base.atPlace i.val) := by
  rw [A.normalized.compare, A.descent]
  unfold OnCover.Pieces.relative numerator baseTerms
  simp only [Fin.prod_univ_three, ite_eq_left, ite_eq_right (show (0 : Fin 3) ≠ 2 by decide),
    ite_eq_right (show (1 : Fin 3) ≠ 2 by decide), one_mul, mul_div_assoc]
  ac_rfl

end CanonicalData

theorem canonicalProduct (A : CanonicalData C D) (V : Finset (Place F)) (hV : S.IsAdmissible V)
    (x : ∀ i : V, T.Pair i.val) : CanonicalProductStatement A V hV x := by
  refine ⟨A.exists_complete V, fun O h => ⟨A.rational_product x h, fun a => ?_⟩⟩
  unfold modified
  simp_rw [A.local_modified x a]
  rw [Finset.prod_mul_distrib, A.base_product x hV h, ← mul_assoc]
  rfl

end Langlands.Stabilization.Vanishing
