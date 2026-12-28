import Langlands.Stabilization.StandardModel.QuotientRealizations

/-! Ellipticity and connected centralizers in arbitrary components. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ComponentCentralizer

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction EllipticLift

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s : ComplexGL n}

theorem cent_neutral (G : Subgroup (ComplexGL n)) (s : ComplexGL n) :
    cent (neutral G) s = cent G s := by rw [cent,neutral_idem,cent]

theorem algebraic (ha : Algebraic G) (s : ComplexGL n) : Algebraic (cent G s) := by
  rw [← cent_neutral]
  exact algebraic_cent ha.neutral (neutral_idem G) s

theorem power (ha : Algebraic G) (hs : s ∈ G) : ∃ k : ℕ, 0 < k ∧ s ^ k ∈ neutral G := by
  obtain ⟨k,hk,_,hp⟩ := (Subgroup.connectedComponentOfOne G).exists_pow_mem_of_index_ne_zero
    (FiniteComponents.order_ne_zero ha) ⟨s,hs⟩
  exact ⟨k,hk,_,hp,rfl⟩

theorem torsion (ha : Algebraic G) (hs : s ∈ G)
    (hf : Finite (Subgroup.center (neutral (cent G s)))) : ∃ k : ℕ, (k : ℂ) ≠ 0 ∧ s^k = 1 := by
  obtain ⟨k,hk,hm⟩ := power ha hs
  let C := cent G s
  let _ := finite_Z (fun _ h => MaximalTorus.exists_weyl h) (algebraic ha s)
  have hz : s^k ∈ Z C := by
    refine ⟨⟨hm,Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl s).pow_left k)⟩,
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    exact (show Commute y s from Subgroup.mem_centralizer_singleton_iff.mp hy.2).pow_right k
  refine ⟨k * Nat.card (Z C),?_,?_⟩
  · exact_mod_cast (Nat.mul_pos hk (Nat.card_pos (α := Z C))).ne'
  · rw [pow_mul]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_,hz⟩ : Z C)))

theorem elliptic (ha : Algebraic G) (hs : s ∈ G) :
    Elliptic G s ↔ Finite (Subgroup.center (neutral (cent G s))) := by
  refine ⟨And.right,fun hf => ⟨?_,hf⟩⟩
  obtain ⟨k,hn,hp⟩ := torsion ha hs hf
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
  simp only [map_sub,map_pow,Polynomial.aeval_X,map_one,← Matrix.toLin'_pow,
    ← Units.val_pow_eq_pow_val,hp,Units.val_one,Matrix.toLin'_one]
  exact sub_self _

theorem reductive (hr : Reductive G) (hs : s ∈ G) {k : ℕ} (hk : (k : ℂ) ≠ 0)
    (hp : s^k = 1) : Reductive (neutral (cent G s)) := by
  rw [← cent_neutral]
  apply CentralizerReductive.normalizing (TorusCentralizer.neutral_reductive hr)
    (neutral_idem G) _ hk hp
  intro i y hy
  exact LoweringMatrices.normal_neutral (fun _ hu =>
    G.mul_mem (G.mul_mem (G.pow_mem hs i) hu) (G.inv_mem (G.pow_mem hs i))) hy

theorem eligible (hr : Reductive G) (hs : s ∈ G) (he : Elliptic G s) :
    Eligible (neutral (cent G s)) := by
  obtain ⟨k,hk,hp⟩ := torsion hr.1 hs he.2
  exact ⟨reductive hr hs hk hp,neutral_idem _,he.2⟩

end Langlands.Stabilization.StandardModel.ComponentCentralizer
