import Langlands.Stabilization.StandardModel.SigmaApplication
import Mathlib.FieldTheory.Separable

/-! # The two weights for finite matrix groups -/

noncomputable section
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

variable {n : ℕ} (G : Subgroup (ComplexGL n)) [Finite G]

theorem neutral_of_finite : neutral G = ⊥ := by
  have h : Subgroup.connectedComponentOfOne G = ⊥ := by
    ext a
    change a ∈ connectedComponent (1 : G) ↔ a ∈ (⊥ : Subgroup G)
    simp
  simp [neutral, h]

theorem reductive_of_finite : Reductive G := by
  constructor
  · intro x hx
    by_contra hn
    have hex (y : G) : ∃ i j, x.val i j ≠ y.val.val i j := by
      by_contra! he
      have h : x = y.val := Units.ext (Matrix.ext he)
      exact hn (h.symm ▸ y.property)
    choose i j hij using hex
    let p (y : G) := MvPolynomial.X (i y,j y) - MvPolynomial.C (y.val.val (i y) (j y))
    let _ := Fintype.ofFinite G
    have hz := hx (∏ y, p y) (by
      intro z hz
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨z,hz⟩ : G)) (by simp [p]))
    rw [map_prod] at hz
    exact (Finset.prod_ne_zero_iff.mpr fun y _ => by simpa [p, sub_eq_zero] using hij y) hz
  · intro U hU _ hc _ _
    have : Finite U := Finite.of_injective (Subgroup.inclusion hU)
      (Subgroup.inclusion_injective hU)
    exact hc.symm.trans (neutral_of_finite U)

/-- A based torus for a finite group, with no roots or coordinates. -/
def finiteBasedTorus : BasedTorus G where
  T := ⊥
  chart := {
    closed := (reductive_of_finite _).1
    rank := 0
    coord := MulEquiv.ofUnique
    regular := by
      intro i j
      refine ⟨MvPolynomial.C ((1 : ComplexGL n).val i j), fun z => ?_⟩
      rw [MvPolynomial.eval_C]
      rfl
    inverse_regular := by intro i; exact Fin.elim0 i }
  le := bot_le
  maximal := by
    intro U _ h _
    exact bot_unique (h.trans (neutral_of_finite G).le)
  positive := ∅
  chamber := by
    refine ⟨0, ?_, ?_⟩
    · exact fun α h => (h.1 (Subsingleton.elim _ _)).elim
    · intro α
      exact iff_of_false (Finset.notMem_empty _) fun h => h.1.1 (Subsingleton.elim _ _)

/-- For a finite group, every element of `R ⊆ G` represents one Weyl coset. -/
def finiteWeylFibre (R : Finset (ComplexGL n)) : WeylFibre G (R : Set (ComplexGL n)) where
  base := finiteBasedTorus G
  W := ↥R
  rep w := w.val
  mem w := ⟨w.property, by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    change y ∈ (⊥ : Subgroup (ComplexGL n)) ↔ w.val * y * w.val⁻¹ ∈ (⊥ : Subgroup (ComplexGL n))
    simp [mul_inv_eq_one]⟩
  complete x hx _ := by
    refine ⟨⟨x,hx⟩, by simp [finiteBasedTorus], ?_⟩
    intro y hy
    exact Subtype.ext (by simpa [finiteBasedTorus, inv_mul_eq_one] using hy)
  action _ := 1
  induced _ _ _ _ _ := by
    have : IsEmpty (Fin (finiteBasedTorus G).chart.rank) := inferInstanceAs (IsEmpty (Fin 0))
    simp [torusCharacter]

theorem finiteWeylFibre_size (R : Finset (ComplexGL n)) :
    weylSize (finiteWeylFibre G R) = R.card := by
  exact Fintype.card_coe R

theorem finiteWeylFibre_average (R : Finset (ComplexGL n)) :
    iWeight (finiteWeylFibre G R) = if R.Nonempty then 1 else 0 := by
  change (weylWeight (ι := Fin 0) ∅ (fun _ : ↥R => 1) : ℝ) = _
  simp [weylWeight, rootSign, Matrix.det_fin_zero, Fintype.card_coe]
  by_cases h : R.Nonempty
  · rw [ite_eq_left h, inv_mul_cancel₀ (by exact_mod_cast h.card_pos.ne')]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem finite_elliptic {x : ComplexGL n} (hx : x ∈ G) : Elliptic G x := by
  constructor
  · let y : G := ⟨x,hx⟩
    have hp : x ^ Nat.card G = 1 := congrArg Subtype.val (pow_card_eq_one' (x := y))
    have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Matrix.toLin'_pow,
      ← Units.val_pow_eq_pow_val, hp, Units.val_one, Matrix.toLin'_one]
    exact sub_self _
  · rw [cent, neutral_of_finite G, bot_inf_eq, neutral_of_finite]
    infer_instance

theorem finite_ellReps {R : Finset (ComplexGL n)} (hR : ∀ x ∈ R, x ∈ G) :
    EllReps G R R := by
  refine ⟨fun x hx => ⟨hx, finite_elliptic G (hR x hx)⟩, ?_⟩
  intro x hx _
  refine ⟨x, ⟨hx,1,(neutral G).one_mem,by simp⟩, ?_⟩
  rintro r ⟨_,g,hg,rfl⟩
  rw [neutral_of_finite G, Subgroup.mem_bot] at hg
  simp [hg]

theorem finite_eWeight (σ : Sigma) (R : Finset (ComplexGL n)) :
    eWeight σ G R = (R.card : ℝ) * σ (n := n) ⊥ := by
  have ho : componentOrder (⊥ : Subgroup (ComplexGL n)) = 1 := by
    apply Subgroup.index_eq_one.mpr
    exact Subsingleton.elim _ _
  unfold eWeight
  have he (s) : (componentOrder (cent G s) : ℝ)⁻¹ * σ (neutral (cent G s)) = σ (n := n) ⊥ := by
    have hc : cent G s = ⊥ := by rw [cent, neutral_of_finite G, bot_inf_eq]
    rw [hc, ho, neutral_of_finite]
    simp
  simp_rw [he]
  simp

theorem SigmaComponent.bot {σ : Sigma} (h : SigmaComponent σ) (m : ℕ) :
    σ (n := m) ⊥ = 1 := by
  let H : Subgroup (ComplexGL m) := ⊥
  have hr : Reductive H := reductive_of_finite H
  let R : Finset (ComplexGL m) := {1}
  have he : Component H 1 = (R : Set _) := by
    ext x
    simp [Component, neutral_of_finite H, R]
  have h' := h H hr 1 H.one_mem
  rw [he] at h'
  have hw := h' (finiteWeylFibre H R) R (finite_ellReps H (by simp [R]))
  rw [finiteWeylFibre_average, finite_eWeight] at hw
  simpa [R] using hw.symm

theorem SigmaStatement.constants_bot (h : SigmaStatement) (m : ℕ) :
    h.constants (n := m) ⊥ = 1 :=
  SigmaComponent.bot (σ := h.constants) h.constants_spec.2.2.1 m

private theorem neutral_set_eq :
    (neutral G : Set (ComplexGL n)) = (({1} : Finset (ComplexGL n)) : Set (ComplexGL n)) := by
  rw [neutral_of_finite G]
  simp

/-- The one-element Weyl group of the identity component. -/
def finiteNeutralFibre : WeylFibre G (neutral G) :=
  (neutral_set_eq G).symm ▸ finiteWeylFibre G {1}

theorem finiteNeutralFibre_size : weylSize (finiteNeutralFibre G) = 1 := by
  have transport {U V : Set (ComplexGL n)} (he : U = V) (D : WeylFibre G U) :
      weylSize (G := G) (S := V) (he ▸ D) = weylSize D := by cases he; rfl
  unfold finiteNeutralFibre
  rw [transport, finiteWeylFibre_size, Finset.card_singleton]

theorem finiteWeylFibre_union (R : Finset (ComplexGL n)) :
    unionWeight (finiteWeylFibre G R) (finiteNeutralFibre G) = (R.card : ℝ) := by
  rw [unionWeight, finiteWeylFibre_size, finiteNeutralFibre_size, finiteWeylFibre_average]
  by_cases h : R.Nonempty
  · simp [h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem finiteWeylFibre_comparison {σ : Sigma} (h : σ (n := n) ⊥ = 1)
    (R : Finset (ComplexGL n)) :
    unionWeight (finiteWeylFibre G R) (finiteNeutralFibre G) = eWeight σ G R := by
  rw [finiteWeylFibre_union, finite_eWeight, h, mul_one]

/-- On two distinct components the full-set average and the elliptic sum differ. -/
theorem finiteWeylFibre_pair {σ : Sigma} (h : σ (n := n) ⊥ = 1)
    {x : ComplexGL n} (hx : x ∈ G) (hne : x ≠ 1) :
    ComponentUnion G (↑({x,1} : Finset (ComplexGL n))) ∧
    EllReps G (↑({x,1} : Finset (ComplexGL n))) {x,1} ∧
    iWeight (finiteWeylFibre G {x,1}) = 1 ∧ eWeight σ G {x,1} = 2 := by
  have hl : ∀ y ∈ ({x,1} : Finset (ComplexGL n)), y ∈ G := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hx
    · exact G.one_mem
  refine ⟨⟨fun y hy => hl y hy, ?_⟩, finite_ellReps G hl, ?_, ?_⟩
  · intro y hy z hz
    have : z = y := by simpa [Component, neutral_of_finite G, mul_inv_eq_one] using hz
    exact this.symm ▸ hy
  · simp [finiteWeylFibre_average]
  · rw [finite_eWeight, h, mul_one, Finset.card_pair hne]
    norm_num

end Langlands.Stabilization.StandardModel
