import Langlands.Theta.FourierWeil.FiniteComposition

/-! # Inversion and unitarity of finite Fourier operators -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup Module
open scoped ComplexConjugate

universe u

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {ψ : AddChar k ℂ} {L M : Submodule k V}

omit [Invertible (2 : k)] in
theorem lagrangian_finrank [FiniteDimensional k V] (ha : η.IsAlt) (hL : IsLagrangian η L) :
    finrank k L + finrank k L = finrank k V + finrank k (η.orthogonal ⊤) := by
  have h : η.orthogonal L = L := hL
  have hle : η.orthogonal ⊤ ≤ L := by
    rw [← h]
    exact fun _ hx l _ => hx l trivial
  have hr := LinearMap.BilinForm.finrank_add_finrank_orthogonal ha.isRefl L
  rw [h, inf_eq_right.mpr hle] at hr
  exact hr

variable [Finite V]

omit [Invertible (2 : k)] in
theorem lagrangian_card (ha : η.IsAlt) (hL : IsLagrangian η L) (hM : IsLagrangian η M) :
    Nat.card L = Nat.card M := by
  have h := (lagrangian_finrank ha hL).trans (lagrangian_finrank ha hM).symm
  have he : finrank k L = finrank k M := by omega
  exact Nat.card_congr (LinearEquiv.ofFinrankEq L M he).toEquiv

omit [Invertible (2 : k)] in
theorem weight_comm (ha : η.IsAlt) (hL : IsLagrangian η L) (hM : IsLagrangian η M) :
    weight L M = weight M L := by
  rw [weight, weight, inf_comm, lagrangian_card ha hL hM]

omit [Invertible (2 : k)] in
theorem weight_pos (L M : Submodule k V) : 0 < weight L M := by
  have h := Nat.card_pos (α := L)
  have h' := Nat.card_pos (α := ↥(L ⊓ M))
  unfold weight
  positivity

private theorem raw_shift_of_notMem (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (f : lagrangianEquivariantSubmodule η ψ L) {w : V} (hw : w ∉ L) :
    raw η ψ L (shift η ψ w f.val) = 0 := by
  let _ := Fintype.ofFinite L
  rw [raw_shift ha hψ hL f]
  let χ := ψ.compAddMonoidHom ((η w).comp L.subtype).toAddMonoidHom
  suffices hs : (∑ a : L, χ a) = 0 by
    change (∑ a : L, χ a) • f.val = 0
    rw [hs, zero_smul]
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro hχ
  have he : ∀ l ∈ L, η w l = 0 := (mem_charOrthogonal_submodule η hψ L).mp (by
    intro l hl
    exact DFunLike.congr_fun hχ (⟨l,hl⟩ : L))
  apply hw
  rw [← hL]
  exact fun l hl => ha.eq_iff.mp (he l hl)

theorem raw_reverse (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (M : Submodule k V) (f : lagrangianEquivariantSubmodule η ψ L) :
    raw η ψ L (raw η ψ M f.val) = ((Nat.card L : ℂ) * Nat.card ↥(L ⊓ M)) • f.val := by
  classical
  let _ := Fintype.ofFinite M
  let p : M → Prop := fun m => m.val ∈ L
  let e : {m : M // p m} ≃ ↥(L ⊓ M) :=
    { toFun := fun m => ⟨m.val.val, m.property, m.val.property⟩
      invFun := fun v => ⟨⟨v.val, v.property.2⟩, v.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [raw_eq_sum_shift η ψ M, map_sum, ← Fintype.sum_subtype_add_sum_subtype p,
    Finset.sum_eq_zero (s := Finset.univ (α := {m : M // ¬ p m}))
      (fun m _ => raw_shift_of_notMem ha hψ hL f m.property), add_zero]
  have ht : ∀ m : {m : M // p m}, shift η ψ m.val f.val = f.val :=
    fun m => shift_fixed ha f m.property
  simp only [ht, raw_self ha, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card (α := {m : M // p m}),
    mul_comm, mul_smul]
  simp only [Nat.cast_smul_eq_nsmul]

theorem fourier_inverse (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (f : lagrangianEquivariantSubmodule η ψ L) :
    fourier ha ψ hL M (fourier ha ψ hM L f) = f := by
  apply Subtype.ext
  have hc : (Nat.card L : ℝ) * Nat.card ↥(L ⊓ M) ≠ 0 := by
    have := Nat.card_pos (α := L)
    have := Nat.card_pos (α := ↥(L ⊓ M))
    positivity
  have hw : (weight L M : ℂ) ^ 2 * ((Nat.card L : ℂ) * Nat.card ↥(L ⊓ M)) = 1 := by
    norm_cast
    rw [weight, inv_pow, Real.sq_sqrt (by positivity), Nat.cast_mul, inv_mul_cancel₀ hc]
  rw [fourier_val, fourier_val, map_smul, raw_reverse ha hψ hL, weight_comm ha hM hL,
    smul_smul, smul_smul, ← sq, hw, one_smul]

/-- The normalized operator as a linear equivalence with the reverse operator as inverse. -/
def fourierEquiv (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L) (hM : IsLagrangian η M) :
    lagrangianEquivariantSubmodule η ψ L ≃ₗ[ℂ] lagrangianEquivariantSubmodule η ψ M where
  toLinearMap := fourier ha ψ hM L
  invFun := fourier ha ψ hL M
  left_inv := fourier_inverse ha hψ hL hM
  right_inv := fourier_inverse ha hψ hM hL

/-- Counting pairing in the ambient space, linear in the first argument. -/
def ambientPair (f g : V → ℂ) : ℂ :=
  let _ := Fintype.ofFinite V
  ∑ z, f z * conj (g z)

omit [AddCommGroup V] in
theorem ambientPair_eq [fv : Fintype V] (f g : V → ℂ) :
    ambientPair f g = ∑ z, f z * conj (g z) := by
  rw [Subsingleton.elim fv (Fintype.ofFinite V)]
  rfl

omit [AddCommGroup V] in
theorem ambientPair_smul_left (c : ℂ) (f g : V → ℂ) :
    ambientPair (c • f) g = c * ambientPair f g := by
  let _ := Fintype.ofFinite V
  simp only [ambientPair_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

omit [AddCommGroup V] in
theorem ambientPair_smul_right (c : ℂ) (f g : V → ℂ) :
    ambientPair f (c • g) = conj c * ambientPair f g := by
  let _ := Fintype.ofFinite V
  simp only [ambientPair_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul,
    mul_left_comm (conj c)]

/-- Counting measure on the quotient in the induced model. -/
def modelPair (f g : lagrangianEquivariantSubmodule η ψ L) : ℂ :=
  (Nat.card L : ℂ)⁻¹ * ambientPair f.val g.val

variable [Finite k]

theorem ambientPair_shift (ha : η.IsAlt) (ψ : AddChar k ℂ) (a : V) (f g : V → ℂ) :
    ambientPair (shift η ψ a f) g = ambientPair f (shift η ψ (-a) g) := by
  let _ := Fintype.ofFinite V
  rw [ambientPair_eq, ambientPair_eq]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun z => ?_
  have hp : η (-a) (a + z) = -η a z := by
    rw [map_neg, LinearMap.neg_apply, map_add, ha.self_eq_zero a, zero_add]
  rw [shift, shift, Equiv.coe_addLeft, neg_add_cancel_left, hp, mul_neg,
    AddChar.map_neg_eq_conj, map_mul (starRingEnd ℂ), starRingEnd_self_apply]
  ring

theorem ambientPair_raw (ha : η.IsAlt) (ψ : AddChar k ℂ) (M : Submodule k V) (f g : V → ℂ) :
    ambientPair (raw η ψ M f) g = ambientPair f (raw η ψ M g) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite M
  rw [raw_eq_sum_shift, raw_eq_sum_shift, ambientPair_eq, ambientPair_eq]
  simp only [Finset.sum_apply, Finset.sum_mul, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg M) _ _ fun m => ?_
  simpa only [ambientPair_eq] using! ambientPair_shift ha ψ m.val f g

theorem fourier_adjoint (ha : η.IsAlt) (hL : IsLagrangian η L) (hM : IsLagrangian η M)
    (f : lagrangianEquivariantSubmodule η ψ L) (g : lagrangianEquivariantSubmodule η ψ M) :
    modelPair (fourier ha ψ hM L f) g = modelPair f (fourier ha ψ hL M g) := by
  have hc := lagrangian_card ha hL hM
  have he : ambientPair (raw η ψ M f.val) g.val = ambientPair f.val (raw η ψ L g.val) := by
    rw [ambientPair_raw ha, raw_self ha g, ambientPair_smul_right,
      ← ambientPair_raw ha ψ L, raw_self ha f, ambientPair_smul_left, hc, map_natCast]
  rw [modelPair, modelPair, fourier_val, fourier_val, ambientPair_smul_left,
    ambientPair_smul_right, he, hc, weight_comm ha hL hM, Complex.conj_ofReal]

theorem fourier_unitary (ha : η.IsAlt) (hψ : ψ ≠ 1) (hL : IsLagrangian η L)
    (hM : IsLagrangian η M) (f g : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (fourier ha ψ hM L f) (fourier ha ψ hM L g) = modelPair f g := by
  rw [fourier_adjoint ha hL hM, fourier_inverse ha hψ hL hM]

omit [Invertible (2 : k)] in
private theorem phase_cancel (ψ : AddChar k ℂ) (a : k) (x y : ℂ) :
    ψ a * x * conj (ψ a * y) = x * conj y := by
  rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj]
  calc
    _ = (ψ a * ψ (-a)) * (x * conj y) := by ring
    _ = _ := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

/-- Evaluation on any section of the quotient gives the counting formula. -/
theorem modelPair_quotient [Fintype (V ⧸ L)] (r : V ⧸ L → V)
    (hr : ∀ q, Submodule.Quotient.mk (r q) = q)
    (f g : lagrangianEquivariantSubmodule η ψ L) :
    modelPair f g = ∑ q, f.val (r q) * conj (g.val (r q)) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite L
  let e : V ≃ (V ⧸ L) × L :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := L.toAddSubgroup)
  let u := fun q => f.val (r q) * conj (g.val (r q))
  have hu (z : V) : f.val z * conj (g.val z) = u (e z).1 := by
    let t := r (e z).1
    have ht : z - t ∈ L := (Submodule.Quotient.eq L).mp (hr (e z).1).symm
    have hf : IsLagrangianEquivariant η ψ L f.val := f.property
    have hg : IsLagrangianEquivariant η ψ L g.val := g.property
    have hp := phase_cancel ψ (⅟2 * η t (z - t)) (f.val t) (g.val t)
    rwa [← hf _ ht, ← hg _ ht, sub_add_cancel] at hp
  have h : (Nat.card L : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [modelPair, ambientPair_eq, Fintype.sum_equiv e _ (fun p => u p.1) hu,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact inv_mul_cancel_left₀ h _

theorem heis_unitary (ha : η.IsAlt) (x : HeisenbergGroup η)
    (f g : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (heis ha ψ L x f) (heis ha ψ L x g) = modelPair f g := by
  let _ := Fintype.ofFinite V
  rw [modelPair, modelPair, ambientPair_eq, ambientPair_eq]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight x.vec) _ _ fun z => ?_
  rw [heis_apply, heis_apply, phase_cancel, phase_cancel]
  rfl

omit [Finite k] in
theorem modelPair_self_pos (f : lagrangianEquivariantSubmodule η ψ L) (hf : f ≠ 0) :
    0 < (modelPair f f).re := by
  let _ := Fintype.ofFinite V
  have hne : ∃ z, f.val z ≠ 0 := by
    by_contra! h
    exact hf (Subtype.ext (funext h))
  obtain ⟨z, hz⟩ := hne
  have hpos : 0 < ∑ x, ‖f.val x‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨z, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hz) _⟩
  have he : modelPair f f = (((Nat.card L : ℝ)⁻¹ * ∑ x, ‖f.val x‖ ^ 2 : ℝ) : ℂ) := by
    rw [modelPair, ambientPair_eq]
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [he, Complex.ofReal_re]
  have := Nat.card_pos (α := L)
  positivity

end Langlands.Theta.FourierWeil
