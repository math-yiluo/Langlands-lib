import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupMatrixUnits
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Schur orthogonality and matrix units in the inverse central character block -/

noncomputable section

open Langlands.FiniteRep Langlands.FiniteRep.VirtualCharacter
  Langlands.FiniteRep.CharacterCompleteness

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}

section Averaging

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Sum of the translates of a linear map in the Hom representation. -/
private def avg (σ : Representation ℂ E W) (ρ : Representation ℂ E V) (X : W →ₗ[ℂ] V) :
    σ.IntertwiningMap ρ where
  toLinearMap := ∑ g : E, (ρ g).comp (X.comp (σ g⁻¹))
  isIntertwining' r := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun g => ?_
    change ρ r (ρ g (X (σ g⁻¹ v))) = ρ (r * g) (X (σ (r * g)⁻¹ (σ r v)))
    rw [map_mul, mul_inv_rev, map_mul]
    simp only [Module.End.mul_apply]
    rw [← Module.End.mul_apply (σ r⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

private theorem avg_trace [FiniteDimensional ℂ V] (ρ : Representation ℂ E V)
    [Representation.IsIrreducible ρ] (X : Module.End ℂ V) :
    ((Module.finrank ℂ V : ℂ) / Fintype.card E) • (avg ρ ρ X).toLinearMap =
      LinearMap.trace ℂ V X • 1 := by
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 (avg ρ ρ X)
  have he : (avg ρ ρ X).toLinearMap = c • 1 := by
    rw [Algebra.algebraMap_eq_smul_one] at hc
    exact congrArg Representation.IntertwiningMap.toLinearMap hc.symm
  have tr (g : E) : LinearMap.trace ℂ V (ρ g * (X * ρ g⁻¹)) = LinearMap.trace ℂ V X := by
    rw [LinearMap.trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have e := congrArg (LinearMap.trace ℂ V) he
  change LinearMap.trace ℂ V (∑ g : E, ρ g * (X * ρ g⁻¹)) = _ at e
  simp only [map_sum, tr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_smul,
    LinearMap.trace_one, smul_eq_mul] at e
  rw [he, smul_smul, div_mul_eq_mul_div, mul_comm _ c, ← e,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end Averaging

private abbrev basis (a : Label Z χ) := Module.finBasis ℂ (rep a.val)

private abbrev act (a : Label Z χ) : Representation ℂ E (rep a.val) := (rep a.val).ρ

private def elementary (a b : Label Z χ) (j : Copies a) (k : Copies b) :
    (rep b.val) →ₗ[ℂ] (rep a.val) :=
  (LinearMap.toMatrix (basis b) (basis a)).symm (Matrix.single j k 1)

private theorem entry_avg (a b : Label Z χ) (i j : Copies a) (k t : Copies b) :
    ratio a * (∑ g : E, matrix a g i j * matrix b g⁻¹ k t) =
      LinearMap.toMatrix (basis b) (basis a)
        (ratio a • (avg (act b) (act a) (elementary a b j k)).toLinearMap) i t := by
  rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  unfold avg
  simp only [map_sum, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.toMatrix_comp (basis b) (basis a) (basis a),
    LinearMap.toMatrix_comp (basis b) (basis b) (basis a)]
  unfold elementary
  rw [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro l _ hl
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
  · simp

private theorem orth_same (a : Label Z χ) (i j k t : Copies a) :
    ratio a * (∑ g : E, matrix a g i j * matrix a g⁻¹ k t) =
      if j = k then (if i = t then 1 else 0) else 0 := by
  have : Representation.IsIrreducible (act a) := isIrreducible_rep a.val
  rw [entry_avg, ratio, avg_trace, map_smul, Matrix.smul_apply, smul_eq_mul,
    LinearMap.trace_eq_matrix_trace ℂ (basis a), elementary, LinearEquiv.apply_symm_apply,
    LinearMap.toMatrix_one, Matrix.one_apply]
  by_cases h : j = k
  · subst k
    rw [Matrix.trace_single_eq_same, one_mul, ite_eq_left rfl]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, zero_mul, ite_eq_right h]

private theorem orth_ne (a b : Label Z χ) (hab : a ≠ b) (i j : Copies a) (k t : Copies b) :
    ratio a * (∑ g : E, matrix a g i j * matrix b g⁻¹ k t) = 0 := by
  have : Representation.IsIrreducible (act a) := isIrreducible_rep a.val
  have : Representation.IsIrreducible (act b) := isIrreducible_rep b.val
  let F := avg (act b) (act a) (elementary a b j k)
  have he : F = 0 := by
    rcases Representation.IsIrreducible.bijective_or_eq_zero F with h | h
    · have hc : classOf (rep b.val) = classOf (rep a.val) :=
        (classOf_eq_iff _ _).mpr ⟨isoOfEquiv (F.ofBijective h)⟩
      rw [classOf_rep, classOf_rep] at hc
      exact (hab (Subtype.ext (Subtype.ext hc.symm))).elim
    · exact h
  rw [entry_avg, show (avg (act b) (act a) (elementary a b j k)).toLinearMap = 0 from
    congrArg Representation.IntertwiningMap.toLinearMap he, smul_zero, map_zero]
  rfl

variable {A : Type v} [Ring A] [Algebra ℂ A] (R : E →* A)

private theorem left_action (r : E) (a : Label Z χ) (i j : Copies a) :
    R r * unitOp R a i j = ∑ k, dualEntry a r k i • unitOp R a k j := by
  calc
    _ = ratio a • ∑ g : E, matrix a (r⁻¹ * g) i j • R g := by
      rw [unitOp, mul_smul_comm, Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun g => ?_
      rw [show (Equiv.mulLeft r) g = r * g from rfl, inv_mul_cancel_left, map_mul, mul_smul_comm]
    _ = _ := by
      have hm (g : E) : matrix a (r⁻¹ * g) = matrix a r⁻¹ * matrix a g := by
        simp only [matrix, map_mul, LinearMap.toMatrix_mul]
      simp only [hm, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [unitOp, smul_comm (dualEntry a r k i) (ratio a), Finset.smul_sum (s := Finset.univ)
        (r := dualEntry a r k i)]
      simp only [mul_smul]
      rfl

private theorem unit_product (a b : Label Z χ) (i j : Copies a) (k l : Copies b) :
    unitOp R a i j * unitOp R b k l =
      ∑ t, (ratio a * (∑ g : E, matrix a g i j * matrix b g⁻¹ k t)) • unitOp R b t l := by
  rw [unitOp, smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, left_action, Finset.smul_sum, mul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  rfl

private theorem product_same (a : Label Z χ) (i j k l : Copies a) :
    unitOp R a i j * unitOp R a k l = if j = k then unitOp R a i l else 0 := by
  rw [unit_product]
  by_cases h : j = k <;> simp [orth_same, h, ite_smul]

private theorem product_ne (a b : Label Z χ) (h : a ≠ b) (i j : Copies a) (k l : Copies b) :
    unitOp R a i j * unitOp R b k l = 0 := by
  simp only [unit_product, orth_ne a b h, zero_smul, Finset.sum_const_zero]

/-- Sum against the character, before scaling by the ratio of degree to group order. -/
private def charSum (a : IrreducibleClass E) : A :=
  ∑ g : E, character a.val g • R g

private theorem charSum_support (hZ : Z ≤ Subgroup.center E)
    (hR : ∀ z : Z, R z.val = (χ z : ℂ)⁻¹ • 1) (a : IrreducibleClass E)
    (ha : charSum R a ≠ 0) : Classification.HasScalarCharacter (rep a).ρ Z.subtype χ := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero ℂ ha
  let f : E → ℂ := fun g => L (R g⁻¹)
  apply hasScalarCharacter_of_pairing_ne_zero Z.subtype (fun z => hZ z.property) χ f
  · apply (mem_centralCovariantFunctions _ _ _).mpr
    intro z g
    have hz : R (z.val)⁻¹ = (χ z : ℂ) • 1 := by
      simpa only [Subgroup.coe_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv] using hR z⁻¹
    change L (R (z.val * g)⁻¹) = (χ z : ℂ) * L (R g⁻¹)
    rw [mul_inv_rev, map_mul, hz, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  · change (Fintype.card E : ℂ)⁻¹ * ∑ g : E, character a.val g⁻¹ * L (R g⁻¹) ≠ 0
    apply mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    rw [← show L (charSum R a) = ∑ g : E, character a.val g⁻¹ * L (R g⁻¹) by
      simp only [charSum, map_sum, map_smul, smul_eq_mul]
      refine Fintype.sum_equiv (Equiv.inv E) _ _ fun g => ?_
      simp]
    exact hL

private theorem diagonal_sum (a : Label Z χ) :
    (∑ i, unitOp R a i i) = ratio a • charSum R a.val := by
  simp only [unitOp, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul, character_val, FDRep.character, LinearMap.trace_eq_matrix_trace ℂ
    (basis a)]
  rfl

private theorem total (hZ : Z ≤ Subgroup.center E)
    (hR : ∀ z : Z, R z.val = (χ z : ℂ)⁻¹ • 1) :
    (∑ a : Label Z χ, ∑ i, unitOp R a i i) = 1 := by
  classical
  have := finite_irreducibleClass (G := E)
  let := Fintype.ofFinite (IrreducibleClass E)
  let δ : E → ℂ := fun g => if g = 1 then 1 else 0
  have hδ : ∀ g h : E, δ (h * g * h⁻¹) = δ g := by
    intro g h
    simp [δ, mul_inv_eq_one, mul_eq_left]
  have hp (a : Label Z χ) : pairing (character a.val.val) δ = ratio a := by
    change (Fintype.card E : ℂ)⁻¹ * (∑ g : E, character a.val.val g⁻¹ * δ g) = _
    simp [δ, character_val, FDRep.char_one, ratio, div_eq_mul_inv, mul_comm]
  calc
    _ = ∑ a : IrreducibleClass E, pairing (character a.val) δ • charSum R a := by
      refine Fintype.sum_of_injective (fun a : Label Z χ => a.val) Subtype.val_injective
        _ _ ?_ ?_
      · intro a ha
        have hz : charSum R a = 0 := by
          by_contra hn
          exact ha ⟨⟨a, charSum_support R hZ hR a hn⟩, rfl⟩
        rw [hz, smul_zero]
      · intro a
        rw [diagonal_sum, hp]
    _ = ∑ g : E, δ g • R g := by
      simp only [charSum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      conv_rhs => rw [eq_sum_pairing_smul δ hδ, Finset.sum_apply, Finset.sum_smul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    _ = 1 := by simp [δ, ite_smul]

theorem matrixUnits : MatrixUnitsStatement.{u, v} := by
  intro E _ _ Z χ hZ A _ _ R hR
  have hsum := total R hZ hR
  refine ⟨hsum, left_action R, product_same R, product_ne R, ?_⟩
  intro T
  constructor
  · intro h a i j
    unfold unitOp
    exact (Commute.sum_right _ _ _ fun g _ => (h g).smul_right _).smul_right _
  · intro h g
    rw [← mul_one (R g), ← hsum, Finset.mul_sum]
    refine Commute.sum_right _ _ _ fun a _ => ?_
    rw [Finset.mul_sum]
    refine Commute.sum_right _ _ _ fun i _ => ?_
    rw [left_action]
    exact Commute.sum_right _ _ _ fun k _ => (h a k i).smul_right _

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
