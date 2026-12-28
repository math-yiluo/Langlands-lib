import Langlands.Stabilization.StandardModel.FiniteComponentLift
import Langlands.Stabilization.StandardModel.CentralQuotientReduction

/-! # Ellipticity through finite central quotients -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.EllipticLift

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaReductions CentralClassWeights
  CentralQuotientReduction InfiniteCenter

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}

def FullWeyl : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H → Nonempty (WeylFibre H H)

theorem finite_of_neutral (he : FullWeyl) (ha : Algebraic A)
    [Finite (neutral A)] : Finite A := by
  have h1 : neutral A = ⊥ := (neutral_idem _).symm.trans (neutral_of_finite _)
  have hr : Reductive A := by
    refine ⟨ha, fun U hu _ hc _ _ => bot_unique ?_⟩
    exact hc.ge.trans ((neutral_mono hu).trans h1.le)
  obtain ⟨D⟩ := he A hr
  let _ := D.finite
  have ht : D.base.T = ⊥ := bot_unique (D.base.le.trans h1.le)
  let f : D.W → A := fun w => ⟨D.rep w,(D.mem w).1⟩
  apply Finite.of_surjective f
  intro x
  have hn : x.val ∈ Subgroup.normalizer (D.base.T : Set _) := by
    rw [ht]
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    simp only [Subgroup.mem_bot,mul_inv_eq_one, mul_eq_left]
  obtain ⟨w,hw,_⟩ := D.complete x.val x.property hn
  rw [ht,Subgroup.mem_bot,inv_mul_eq_one] at hw
  exact ⟨w,Subtype.ext hw⟩

def Z (G : Subgroup (ComplexGL n)) := G ⊓ Subgroup.centralizer (G : Set _)

private theorem algebraic_Z (hg : Algebraic A) : Algebraic (Z A) := by
  intro x hx
  refine ⟨hg x (fun p hp => hx p fun z hz => hp z hz.1),Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro y hy
  exact ParameterImage.algebraic_commutes _ _ _ hx fun z hz =>
    Subgroup.mem_centralizer_iff.mp hz.2 y hy

theorem finite_Z (he : FullWeyl) (ha : Algebraic A)
    [Finite (Subgroup.center (neutral A))] : Finite (Z A) := by
  have h : neutral (Z A) ≤ neutral A := neutral_mono inf_le_left
  let f (x : neutral (Z A)) : Subgroup.center (neutral A) := ⟨⟨x.val,h x.property⟩,by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp
      (neutral_le_self (Z A) x.property).2 y.val (neutral_le_self _ y.property))⟩
  have hf : Finite (neutral (Z A)) := Finite.of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun u : Subgroup.center (neutral A) => u.val.val) h)
  exact finite_of_neutral he (algebraic_Z ha)

theorem algebraic_cent (ha : Algebraic A) (hc : neutral A = A) (s : ComplexGL n) :
    Algebraic (cent A s) := by
  rw [cent,hc]
  intro x hx
  refine ⟨ha x (fun p hp => hx p fun z hz => hp z hz.1),?_⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  exact (ParameterImage.algebraic_commutes _ _ _ hx fun z hz =>
    (Subgroup.mem_centralizer_singleton_iff.mp hz.2).symm).symm

theorem finite_order_of_weyl (he : FullWeyl) (ha : Algebraic A) (hc : neutral A = A)
    (s : A) (hf : Finite (Subgroup.center (neutral (cent A s.val)))) :
    ∃ k : ℕ, (k : ℂ) ≠ 0 ∧ s.val ^ k = 1 := by
  let C := cent A s.val
  let _ := finite_Z he (algebraic_cent ha hc s.val)
  have hs : s.val ∈ Z C := by
    refine ⟨⟨by rw [hc]; exact s.property,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩,
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.mp hy.2
  have hp : s.val ^ Nat.card (Z C) = 1 :=
    congrArg (fun t : Z C => t.val) (pow_card_eq_one' (x := (⟨s.val,hs⟩ : Z C)))
  have hn : (Nat.card (Z C) : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Z C)).ne'
  exact ⟨_,hn,hp⟩

theorem finite_order (he : EnumerationInput) (ha : Algebraic A) (hc : neutral A = A)
    (s : A) (hf : Finite (Subgroup.center (neutral (cent A s.val)))) :
    ∃ k : ℕ, (k : ℂ) ≠ 0 ∧ s.val ^ k = 1 :=
  finite_order_of_weyl (fun H h => (he H h).1) ha hc s hf

theorem elliptic_iff (he : FullWeyl) (ha : Algebraic A) (hc : neutral A = A)
    (s : A) : Elliptic A s.val ↔ Finite (Subgroup.center (neutral (cent A s.val))) := by
  refine ⟨And.right,fun hf => ⟨?_,hf⟩⟩
  obtain ⟨k,hn,hp⟩ := finite_order_of_weyl he ha hc s hf
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
  simp only [map_sub,map_pow,Polynomial.aeval_X,map_one,← Matrix.toLin'_pow,
    ← Units.val_pow_eq_pow_val,hp,Units.val_one,Matrix.toLin'_one]
  exact sub_self _

theorem center_iff (ha : Eligible A) (hb : Eligible B) {q : A →* B} (hq : CentralQuotient q)
    (s : A) : Finite (Subgroup.center (neutral (cent A s.val))) ↔
      Finite (Subgroup.center (neutral (cent B (q s).val))) := by
  obtain ⟨p,hp,hk⟩ := CentralClassWeights.restrict hq s (FiniteComponentLift.image ha hb hq s)
  let _ := ker_finite ha hq
  have hf : Finite (L s ⊓ q.ker : Subgroup A) :=
    Finite.of_injective (Subgroup.inclusion inf_le_right) (Subgroup.inclusion_injective _)
  have hne : Nat.card p.ker ≠ 0 := by rw [hk]; exact Nat.card_pos.ne'
  let _ := Nat.finite_of_card_ne_zero hne
  have h := center_order (neutral_idem _) p hp
  constructor
  · intro ht
    apply Nat.finite_of_card_ne_zero
    intro hz
    rw [hz,mul_zero] at h
    exact Nat.card_pos.ne' h.symm
  · intro ht
    apply Nat.finite_of_card_ne_zero
    rw [← h]
    exact mul_ne_zero hne Nat.card_pos.ne'

theorem elliptic (he : FullWeyl) (ha : Eligible A) (hb : Eligible B)
    {q : A →* B} (hq : CentralQuotient q) (s : A) :
    Elliptic A s.val ↔ Elliptic B (q s).val := by
  rw [elliptic_iff he ha.1.1 ha.2.1,elliptic_iff he hb.1.1 hb.2.1]
  exact center_iff ha hb hq s

theorem geometry (he : EnumerationInput) (D : Choices)
    (hw : ∀ {k l : ℕ} {U : Subgroup (ComplexGL k)} {V : Subgroup (ComplexGL l)}
      (hu : Eligible U) (hv : Eligible V) (q : U →* V), CentralQuotient q →
      iWeight (D.weyl U hu) = iWeight (D.weyl V hv))
    (hr : ∀ {k : ℕ} {U : Subgroup (ComplexGL k)}, Eligible U →
      ∀ s : U, Proper s → Reductive (neutral (cent U s.val))) : Geometry D where
  weyl := hw
  elliptic ha hb _ hq := elliptic (fun H h => (he H h).1) ha hb hq
  image ha hb _ hq s _ := FiniteComponentLift.image ha hb hq s
  reductive := hr

end Langlands.Stabilization.StandardModel.EllipticLift
