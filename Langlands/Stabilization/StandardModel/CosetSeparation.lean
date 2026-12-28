import Langlands.Stabilization.StandardModel.TorusAverage

/-! Polynomial separation of a central subgroup from its other cosets. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CosetSeparation

open Endoscopy.Parameter Coefficient MvPolynomial LaurentImage SigmaRecursion

variable {n : ℕ} {G K : Subgroup (ComplexGL n)}

theorem chart (hr : Reductive G) (ha : Algebraic K) (hle : K ≤ G)
    (hz : ∀ z ∈ K, ∀ g ∈ G, g*z = z*g) : Nonempty (TorusChart (neutral K)) := by
  have hk : Reductive K := by
    refine ⟨ha,fun U hu h1 h2 _ h3 => hr.2 U (hu.trans hle) h1 h2 ?_ h3⟩
    intro g hg z hu'
    rw [hz z (hu hu') g hg,mul_inv_cancel_right]
    exact hu'
  obtain ⟨P⟩ := MaximalTorus.exists_based K
  have hh := MaximalTorus.centralizer hk P.chart P.le P.maximal
  have hl : K ≤ Subgroup.centralizer (P.T : Set _) := by
    intro z hm
    exact Subgroup.mem_centralizer_iff.mpr fun g hg => hz z hm g (hle (neutral_le_self _ (P.le hg)))
  rw [inf_eq_left.mpr hl] at hh
  rw [le_antisymm hh P.le]
  exact ⟨P.chart⟩

def Invariant (K : Subgroup (ComplexGL n)) (p : Equations n) : Prop :=
  ∀ z ∈ K, ∀ x, eval (matrixCoords (z*x)) p = eval (matrixCoords x) p

theorem invariant (ha : Algebraic K) (c : TorusChart (neutral K)) (p : Equations n) :
    ∃ (Q : Equations n) (a : ℂ), a ≠ 0 ∧ Invariant K Q ∧
      ∀ x b, (∀ z ∈ K, eval (matrixCoords (z*x)) p = b) → eval (matrixCoords x) Q = a*b := by
  obtain ⟨q,k,hk,hi,hq⟩ := TorusAverage.invariant c p
  let D := Subgroup.connectedComponentOfOne K
  let : Finite (K ⧸ D) := FiniteComponents.finite ha
  let := Fintype.ofFinite (K ⧸ D)
  choose r hr using (QuotientGroup.mk_surjective (s := D))
  choose f hf using fun i => matrixCoords_translate (r i).val 1 q
  let Q := ∑ i, f i
  have he (x) : eval (matrixCoords x) Q = ∑ i, eval (matrixCoords ((r i).val*x)) q := by
    simp only [Q,map_sum,hf,mul_one]
  refine ⟨Q,Fintype.card (K ⧸ D) * (k : ℂ),mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast hk.ne'),?_,?_⟩
  · intro z hz x
    let u : K := ⟨z,hz⟩
    let e := Equiv.mulRight (QuotientGroup.mk u : K ⧸ D)
    rw [he,he]
    apply Fintype.sum_equiv e
    intro i
    have hm : r i * u / r (e i) ∈ D := by
      apply QuotientGroup.eq_iff_div_mem.mp
      rw [QuotientGroup.mk_mul,hr,hr]
      rfl
    have ht : ((r i * u / r (e i) : K).val) ∈ neutral K := ⟨_,hm,rfl⟩
    simpa only [Subgroup.coe_div,Subgroup.coe_mul,← mul_assoc,div_mul_cancel,u] using
      hi _ ht ((r (e i)).val * x)
  · intro x b hb
    rw [he]
    have h (i) : eval (matrixCoords ((r i).val*x)) q = k*b := by
      apply hq
      intro t ht
      rw [← mul_assoc]
      exact hb _ (K.mul_mem (neutral_le_self _ ht) (r i).property)
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem separate (ha : Algebraic K) (c : TorusChart (neutral K)) {g} (hg : g ∉ K) :
    ∃ p : Equations n, Invariant K p ∧ eval (matrixCoords 1) p = 0 ∧ eval (matrixCoords g) p ≠ 0 := by
  let I := vanishingIdeal ℂ (matrixLocus (K : Set (ComplexGL n)))
  let J := vanishingIdeal ℂ (matrixLocus {x | x*g⁻¹ ∈ K})
  have ht : I ⊔ J = ⊤ := by
    by_contra hn
    obtain ⟨v,hv⟩ := CountableLocus.point _ hn
    have hi : v ∈ zeroLocus ℂ I := fun p hp => hv _ (Ideal.mem_sup_left hp)
    have hj : v ∈ zeroLocus ℂ J := fun p hp => hv _ (Ideal.mem_sup_right hp)
    rw [show zeroLocus ℂ I = _ from ha.locus] at hi
    rw [show zeroLocus ℂ J = _ from ha.locus_translate g] at hj
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨y,hy,he⟩ := hj
    obtain rfl := matrixCoords_injective he
    apply hg
    simpa using K.mul_mem (K.inv_mem (show y*g⁻¹ ∈ K from hy)) hx
  obtain ⟨p,hp,r,hr,hpr⟩ := Submodule.mem_sup.mp (show (1 : Equations n) ∈ I ⊔ J by rw [ht]; trivial)
  obtain ⟨Q,a,ha',hi,hq⟩ := invariant ha c p
  refine ⟨Q,hi,?_,?_⟩
  · rw [hq _ 0,mul_zero]
    intro z hz
    rw [mul_one]
    exact hp _ ⟨z,hz,rfl⟩
  · rw [hq _ 1,mul_one]
    · exact ha'
    intro z hz
    have hv : eval (matrixCoords (z*g)) r = 0 := hr _ ⟨z*g,show z*g*g⁻¹ ∈ K by simpa, rfl⟩
    rw [← add_zero (eval _ p),← hv,← map_add,hpr,map_one]

theorem equations (ha : Algebraic K) (c : TorusChart (neutral K)) :
    ∃ E : Finset (Equations n), (∀ p ∈ E, Invariant K p) ∧
      ∀ g, g ∈ K ↔ ∀ p ∈ E, eval (matrixCoords g) p = 0 := by
  let S : Set (Equations n) := {p | Invariant K p ∧ eval (matrixCoords 1) p = 0}
  have h : (Submodule.span (Equations n) S).FG := IsNoetherian.noetherian _
  obtain ⟨E,hE,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp h
  refine ⟨E,fun p hp => (hE hp).1,fun g => ⟨?_,?_⟩⟩
  · intro hg p hp
    simpa only [mul_one] using ((hE hp).1 g hg 1).trans (hE hp).2
  · intro hg
    by_contra hn
    obtain ⟨p,hi,h1,hg'⟩ := separate ha c hn
    have hp : p ∈ Submodule.span (Equations n) (E : Set _) :=
      he ▸ (Submodule.subset_span (s := S) ⟨hi,h1⟩)
    have hl : Submodule.span (Equations n) (E : Set _) ≤ RingHom.ker (eval (matrixCoords g)) :=
      Submodule.span_le.mpr fun _ hm => hg _ hm
    exact hg' (hl hp)

end Langlands.Stabilization.StandardModel.CosetSeparation
