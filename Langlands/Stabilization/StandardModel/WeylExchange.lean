import Langlands.Stabilization.StandardModel.PairDiagonal

/-! A reduction to an identity involving only normalizer sums on centralizers. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylExchange

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction CommutingPair
  InnerComponent PairDiagonal

variable {n : ℕ} {G H : Subgroup (ComplexGL n)} {s r u : ComplexGL n}

def average (H : Subgroup (ComplexGL n)) (S : Set (ComplexGL n)) : ℝ :=
  if h : Nonempty (WeylFibre H S) ∧ Nonempty (WeylFibre H (neutral H)) then
    unionWeight (Classical.choice h.1) (Classical.choice h.2) else 0

theorem realize (hr : Reductive H) {S} (hS : ComponentUnion H S) :
    ∃ (D : WeylFibre H S) (D₀ : WeylFibre H (neutral H)), average H S = unionWeight D D₀ := by
  have he : Component H 1 = (neutral H : Set _) := by ext; simp [Component]
  have hn : ComponentUnion H (neutral H) := he ▸ union_component H.one_mem
  have h := And.intro (ComponentTransversal.enumerations H hr S hS).1
    (ComponentTransversal.enumerations H hr _ hn).1
  exact ⟨_,_,dite_eq_left h⟩

theorem average_eq (hr : Reductive H) {S} (hS : ComponentUnion H S)
    (D : WeylFibre H S) (D₀ : WeylFibre H (neutral H)) : average H S = unionWeight D D₀ := by
  obtain ⟨F,F₀,h⟩ := realize hr hS
  have he : Component H 1 = (neutral H : Set _) := by ext; simp [Component]
  have hn : ComponentUnion H (neutral H) := he ▸ union_component H.one_mem
  have hw := WeylIndependence.independent TorusTransport.conjugacy hr hS F D
  rw [h,unionWeight,unionWeight,hw.1,hw.2,
    (WeylIndependence.independent TorusTransport.conjugacy hr hn F₀ D₀).1]

def sum (G : Subgroup (ComplexGL n)) (u : ComplexGL n) (R : Finset (ComplexGL n)) : ℝ :=
  ∑ s ∈ R, (componentOrder (cent G s) : ℝ)⁻¹ * average (full G s) (sectionAt G s u)

def Exchange : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H →
    ¬Nonempty (TorusChart (neutral H)) → ∀ g ∈ H,
    (∀ z ∈ Component H g, ¬Commutes H z) → Finite (FixedCenter.fixed H g) →
    ∀ R T, Reps H g R → Reps H 1 T → sum H 1 R = sum H g T

def rank (H : Subgroup (ComplexGL n)) := Module.finrank ℂ (matrixSpan (neutral H))

def Law (H : Subgroup (ComplexGL n)) : Prop :=
  ∀ g ∈ H, ∀ (D : WeylFibre H (Component H g)) R, EllReps H (Component H g) R →
    iWeight D = eWeight ConnectedTransversal.constants H R

def Smaller (G : Subgroup (ComplexGL n)) : Prop :=
  ∀ H : Subgroup (ComplexGL n), Reductive H → rank H < rank G → Law H

theorem smaller (h : ¬Commutes G s) : rank (full G s) < rank G := by
  have hn : cent (neutral G) s ≠ neutral G := by
    rw [ComponentCentralizer.cent_neutral]
    exact mt cent_eq.mp h
  unfold rank
  rw [CommutingPair.connected,← ComponentCentralizer.cent_neutral G s]
  exact Submodule.finrank_lt_finrank_of_lt
    (span_lt_of_cent_ne (CentralQuotientReduction.neutral_idem G) s hn)

theorem lower (ih : Smaller G) (hf : Reductive (full G s))
    (h : ¬(Commutes G s ∧ s*u = u*s)) {T} (ht : EllReps (full G s) (sectionAt G s u) T) :
    average (full G s) (sectionAt G s u) = eWeight ConnectedTransversal.constants (full G s) T := by
  obtain ⟨D,D₀,he⟩ := realize hf (union_section G s u)
  rw [he]
  apply union_of_component TorusTransport.conjugacy hf (union_section G s u) _ D D₀ T ht
  intro g hg
  by_cases hc : Commutes G s
  · rw [PairDiagonal.empty hc (fun hu => h ⟨hc,hu⟩)] at hg
    exact False.elim hg
  exact ih _ hf (smaller hc) g hg.1

theorem left (hr : Reductive G) (hg : r ∈ G) (ho : ∀ z ∈ Component G r, ¬Commutes G z)
    (ih : Smaller G) (D : Enumeration G r 1) : sum G 1 D.first = D.sum := by
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hm,he⟩ := D.outer.1 x hx
  have h := mem_group hg hm
  rw [lower ih (reductive hr h (torsion h he)) (fun hc => ho x hm hc.1) (D.inner x hx)]

theorem difference (hr : Reductive G) (hg : r ∈ G) (ih : Smaller G)
    (E : Enumeration G 1 r) (F : WeylFibre G (Component G r)) {R}
    (hR : EllReps G (Component G r) R) :
    sum G r E.first - E.sum =
      (∑ x ∈ E.first with Commutes G x ∧ x*r = r*x, (componentOrder (cent G x) : ℝ)⁻¹) *
        (iWeight F - eWeight ConnectedTransversal.constants G R) := by
  rw [sum,Enumeration.sum,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hm,he⟩ := E.outer.1 x hx
  have h := mem_group G.one_mem hm
  have hf := reductive hr h (torsion h he)
  have ht := E.inner x hx
  rw [← mul_sub]
  split_ifs with hc
  · have hU := union_section G x r
    rw [section_eq hc.1 hg hc.2] at ht hU ⊢
    obtain ⟨D,D₀,hd⟩ := realize hf hU
    rw [hd,transfer (neutral_eq hc.1) hr hg D D₀ ht F hR]
  · rw [lower ih hf hc ht,sub_self,mul_zero]

theorem positive (ha : Algebraic G) (hg : r ∈ G) (hf : Finite (FixedCenter.fixed G r))
    (E : Enumeration G 1 r) :
    0 < ∑ x ∈ E.first with Commutes G x ∧ x*r = r*x, (componentOrder (cent G x) : ℝ)⁻¹ := by
  apply Finset.sum_pos
  · intro x _
    have hx := Nat.pos_of_ne_zero (FiniteComponents.order_ne_zero (ComponentCentralizer.algebraic ha x))
    exact inv_pos.mpr (by exact_mod_cast hx)
  · exact ⟨1,Finset.mem_filter.mpr ⟨one_mem ha hg hf E,fun _ _ => by simp,by simp⟩⟩

theorem outer (ex : Exchange) (hr : Reductive G) (hn : ¬Nonempty (TorusChart (neutral G)))
    (hg : r ∈ G) (ho : ∀ z ∈ Component G r, ¬Commutes G z)
    (hf : Finite (FixedCenter.fixed G r)) (ih : Smaller G)
    (F : WeylFibre G (Component G r)) {R} (hR : EllReps G (Component G r) R) :
    iWeight F = eWeight ConnectedTransversal.constants G R := by
  obtain ⟨D⟩ := exists_enum hr hg 1
  obtain ⟨E⟩ := exists_enum hr G.one_mem r
  have h := difference hr hg ih E F hR
  rw [← ex G hr hn r hg ho hf _ _ D.outer E.outer,left hr hg ho ih D,
    D.interchange E hr.1 hg G.one_mem,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (positive hr.1 hg hf E).ne')

theorem step (t : TorusComparisonStatement) (ex : Exchange) (hr : Reductive G)
    (ih : Smaller G) : Law G := by
  intro g hg D R hR
  by_cases h : Nonempty (TorusChart (neutral G))
  · obtain ⟨D'⟩ := MaximalTorus.exists_weyl hr
    rw [(t G h g hg (SigmaReductions.power TorusTransport.conjugacy hr D' hg) D).2.2.2
      R hR ConnectedTransversal.constants]
    unfold ConnectedTransversal.constants
    rw [SigmaReductions.value_bot t,mul_one]
  by_cases ho : ∀ z ∈ Component G g, ¬Commutes G z
  · rcases finite_or_infinite (FixedCenter.fixed G g) with hf | hf
    · exact outer ex hr h hg ho hf ih D hR
    · exact ComponentTransversal.compare hr (union_component hg) (FixedCenter.vanish hr hg) D hR
  push Not at ho
  obtain ⟨z,hz,hc⟩ := ho
  have hh := sample hr (mem_group hg hz) hc
  rw [SigmaUnionReduction.same.mpr hz] at hh
  exact ComponentTransversal.compare hr (union_component hg) hh D hR

theorem law (t : TorusComparisonStatement) (ex : Exchange) (G : Subgroup (ComplexGL n))
    (hr : Reductive G) : Law G :=
  step t ex hr (fun H hH _ => law t ex H hH)
termination_by rank G

theorem reduce (t : TorusComparisonStatement) (ex : Exchange) : SigmaStatement := by
  have hc : SigmaComponent ConnectedTransversal.constants := fun G hr => law t ex G hr
  exact sigma_of_laws sigmaUniqueness ComponentTransversal.enumerations
    QuotientComponents.realizations (SigmaMatrixReduction.system ConnectedTransversal.connected)
    ComponentTransversal.quotient hc (sigmaUnion_of_component TorusTransport.conjugacy hc)

end Langlands.Stabilization.StandardModel.WeylExchange
