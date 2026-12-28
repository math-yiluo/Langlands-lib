import Langlands.Stabilization.StandardModel.ComponentTransversal

/-! Full centralizers and relevance for the commuting-pair comparison. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CommutingPair

open Endoscopy.Parameter Coefficient SigmaRecursion InfiniteCenter EllipticLift
  CentralQuotientReduction

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t : ComplexGL n}

def full (G : Subgroup (ComplexGL n)) (s : ComplexGL n) : Subgroup (ComplexGL n) :=
  G ⊓ Subgroup.centralizer {s}

theorem le (G : Subgroup (ComplexGL n)) (s : ComplexGL n) : cent G s ≤ full G s :=
  inf_le_inf_right _ (neutral_le_self _)

theorem connected (G : Subgroup (ComplexGL n)) (s : ComplexGL n) :
    neutral (full G s) = neutral (cent G s) := by
  apply le_antisymm _ (neutral_mono (le G s))
  have h : neutral (full G s) ≤ cent G s :=
    le_inf (neutral_mono inf_le_left) ((neutral_le_self _).trans inf_le_right)
  exact (neutral_idem _).ge.trans (neutral_mono h)

theorem algebraic (ha : Algebraic G) (s : ComplexGL n) : Algebraic (full G s) := by
  intro x hx
  refine ⟨ha x (fun p hp => hx p fun z hz => hp z hz.1),?_⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  exact (ParameterImage.algebraic_commutes _ _ _ hx fun z hz =>
    (Subgroup.mem_centralizer_singleton_iff.mp hz.2).symm).symm

theorem reductive_of_neutral (ha : Algebraic G) (hr : Reductive (neutral G)) : Reductive G := by
  refine ⟨ha,?_⟩
  intro U hU hu hc hn he
  exact hr.2 _ (hc.ge.trans (neutral_mono hU)) hu hc
    (fun g hg => hn g (neutral_le_self _ hg)) he

theorem reductive (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) :
    Reductive (full G s) := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  apply reductive_of_neutral (algebraic hr.1 s)
  rw [connected]
  exact ComponentCentralizer.reductive hr hs (by exact_mod_cast hk.ne') hp

theorem swap (G : Subgroup (ComplexGL n)) (s t : ComplexGL n) :
    full (full G s) t = full (full G t) s := by simp only [full,inf_right_comm]

theorem neutral_pair (G : Subgroup (ComplexGL n)) (s t : ComplexGL n) :
    neutral (cent (full G s) t) = neutral (cent (full G t) s) := by
  rw [← connected,swap,connected]

theorem elliptic_swap (ha : Algebraic G) (hs : s ∈ G) (ht : t ∈ full G s) :
    Elliptic (full G s) t ↔ Elliptic (full G t) s := by
  have h : s ∈ full G t := ⟨hs,Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp ht.2).symm⟩
  rw [ComponentCentralizer.elliptic (algebraic ha _) ht,
    ComponentCentralizer.elliptic (algebraic ha _) h,neutral_pair]

def Relevant (G : Subgroup (ComplexGL n)) (s : ComplexGL n) : Prop := Finite (Z (full G s))

theorem torsion (hs : s ∈ G) (h : Relevant G s) : IsOfFinOrder s := by
  have hm : s ∈ Z (full G s) := by
    refine ⟨⟨hs,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩,?_⟩
    exact Subgroup.mem_centralizer_iff.mpr fun _ hx =>
      Subgroup.mem_centralizer_singleton_iff.mp hx.2
  let _ : Finite (Z (full G s)) := h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card (Z (full G s)),Nat.card_pos,?_⟩
  exact congrArg (fun x : Z (full G s) => x.val) (pow_card_eq_one' (x := ⟨s,hm⟩))

theorem relevant (ha : Algebraic G) (ht : t ∈ full G s) (he : Elliptic (full G s) t) :
    Relevant G s := by
  have hf : Finite (Subgroup.center (neutral (full (full G s) t))) := by
    rw [connected]
    exact he.2
  let _ := finite_Z EllipticTorus.weyl (algebraic (algebraic ha s) t)
  have h : Z (full G s) ≤ Z (full (full G s) t) := by
    intro x hx
    refine ⟨⟨hx.1,Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_iff.mp hx.2 _ ht).symm⟩,?_⟩
    exact Subgroup.mem_centralizer_iff.mpr fun y hy => Subgroup.mem_centralizer_iff.mp hx.2 _ hy.1
  exact Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective _)

end Langlands.Stabilization.StandardModel.CommutingPair
