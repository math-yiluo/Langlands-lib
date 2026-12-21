import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCharacters

/-! # Character inversion, essential support and the diagonal character identity -/

noncomputable section

open Langlands.FiniteRep Langlands.FiniteRep.VirtualCharacter
  Langlands.FiniteRep.CharacterCompleteness
open scoped TensorProduct ComplexConjugate

universe u v w

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {P : Type v} {D : Type w}

theorem trace_conjugate (a : Label Z χ) {r s : E} (h : IsConj r s) : trace a s = trace a r := by
  obtain ⟨x, rfl⟩ := isConj_iff.mp h
  exact character_conj a.val.val r x

theorem trace_translate (a : Label Z χ) (z : Z) (r : E) :
    trace a (z.val * r) = (χ z : ℂ) * trace a r := by
  have hz : (rep a.val).ρ z.val = (χ z : ℂ) • 1 := LinearMap.ext (a.property z)
  rw [trace, character_val, FDRep.character, map_mul, hz, smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul]
  rfl

variable [Fintype E]

theorem trace_inv (a : Label Z χ) (r : E) : trace a r⁻¹ = conj (trace a r) := by
  rw [trace, character_val]
  exact FiniteCharacter.character_inv_eq_star (rep a.val).ρ r

variable (π : Label Z χ → P) (dual : P → D)

/-- The finite Fourier inversion (2.4), with values in the free vector space. -/
theorem inversion (a : Label Z χ) :
    (Fintype.card E : ℂ)⁻¹ • ∑ r : E, trace a r • virtual π r = Finsupp.single (π a) 1 := by
  classical
  have h (b : Label Z χ) :
      (Fintype.card E : ℂ)⁻¹ * ∑ r : E, trace a r * trace b r⁻¹ = if b = a then 1 else 0 := by
    simp_rw [mul_comm (trace a _)]
    rw [show b = a ↔ b.val = a.val from Subtype.ext_iff]
    exact pairing_irreducible a.val b.val
  simp only [virtual, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : Label Z χ, Finsupp.single (π b)
        ((Fintype.card E : ℂ)⁻¹ * ∑ r : E, trace a r * trace b r⁻¹) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact (map_sum (Finsupp.singleAddHom (π b)) _ _).symm
    _ = _ := by simp [h, apply_ite (Finsupp.single _)]

theorem translate (z : Z) (r : E) :
    virtual π (z.val * r) = (χ z : ℂ)⁻¹ • virtual π r ∧
    contragredient π dual (z.val * r) = (χ z : ℂ) • contragredient π dual r ∧
    diagonal π dual (z.val * r) = diagonal π dual r := by
  have h (a : Label Z χ) : trace a (z.val * r)⁻¹ = (χ z : ℂ)⁻¹ * trace a r⁻¹ := by
    rw [mul_inv_rev, show trace a (r⁻¹ * z.val⁻¹) = trace a ((z⁻¹ : Z).val * r⁻¹) from
      by rw [trace, character_val, FDRep.char_mul_comm]; rfl]
    rw [trace_translate, map_inv, Units.val_inv_eq_inv_val]
  have hv : virtual π (z.val * r) = (χ z : ℂ)⁻¹ • virtual π r := by
    simp only [virtual, h, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  have hw : contragredient π dual (z.val * r) = (χ z : ℂ) • contragredient π dual r := by
    simp only [contragredient, trace_translate, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  refine ⟨hv, hw, ?_⟩
  rw [diagonal, hv, hw, TensorProduct.smul_tmul_smul,
    inv_mul_cancel₀ (χ z).ne_zero, one_smul]
  rfl

theorem conjugate {r s : E} (h : IsConj r s) :
    virtual π s = virtual π r ∧ diagonal π dual s = diagonal π dual r := by
  simp only [diagonal, virtual, contragredient, trace_inv, fun a => trace_conjugate a h, and_self]

theorem inessential {r : E} (hr : ¬ Essential Z χ r) :
    virtual π r = 0 ∧ diagonal π dual r = 0 := by
  unfold Essential at hr
  push Not at hr
  obtain ⟨z, hz, hχ⟩ := hr
  have hv : virtual π r = 0 := by
    by_contra hn
    have eq := (translate π dual z r).1.symm.trans (conjugate π dual hz).1
    have hs : (χ z : ℂ)⁻¹ = 1 := smul_left_injective ℂ hn (eq.trans (one_smul ℂ _).symm)
    exact hχ (Units.ext (inv_eq_one.mp hs))
  exact ⟨hv, by simp [diagonal, hv]⟩

/-- Evaluation of (4.3) on the diagonal tensor, with the order of places exchanged. -/
theorem weightedSum_eq (r : E) (J : D × P → ℂ) (L : (P × D →₀ ℂ) →ₗ[ℂ] ℂ)
    (h : ∀ a b, J (dual (π b), π a) = L (Finsupp.single (π a, dual (π b)) 1)) :
    weightedSum π dual r J = L (diagonal π dual r) := by
  unfold weightedSum
  simp only [diagonal, virtual, contragredient, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum, finsuppTensorFinsuppLid_single_tmul_single, h]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, ← Finsupp.smul_single_one _ (trace a r⁻¹ * trace b r), map_smul, smul_eq_mul,
    mul_comm (trace a r⁻¹)]

/-- The product of a virtual trace and a conjugated virtual trace in (6.2). -/
theorem weightedSum_factored (r : E) (f g : P → ℂ) (J : D × P → ℂ)
    (h : ∀ a b, J (dual (π b), π a) = f (π a) * conj (g (π b))) :
    weightedSum π dual r J = Finsupp.lift ℂ ℂ P f (virtual π r) *
      conj (Finsupp.lift ℂ ℂ P g (virtual π r)) := by
  have ev (u : P → ℂ) (a : Label Z χ) :
      Finsupp.lift ℂ ℂ P u (Finsupp.single (π a) (trace a r⁻¹)) = trace a r⁻¹ * u (π a) := by
    simp [Finsupp.lift_apply]
  simp only [weightedSum, virtual, map_sum, ev, map_mul, h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← trace_inv, inv_inv]
  ring

/-- A central average of the indicator of the class of an essential lift. -/
private theorem detecting_function (hZ : Z ≤ Subgroup.center E) {r : E} (hr : Essential Z χ r) :
    ∃ f : E → ℂ, (∀ x y, f (y * x * y⁻¹) = f x) ∧
      f ∈ centralCovariantFunctions Z.subtype χ ∧ f r ≠ 0 := by
  classical
  let f (x : E) := ∑ z : Z, if IsConj r (z.val⁻¹ * x) then (χ z : ℂ) else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y
    refine Finset.sum_congr rfl fun z _ => ?_
    have hc : IsConj (z.val⁻¹ * x) (z.val⁻¹ * (y * x * y⁻¹)) := by
      refine isConj_iff.mpr ⟨y, ?_⟩
      rw [← mul_assoc y, Subgroup.mem_center_iff.mp (hZ (Z.inv_mem z.property)) y]
      simp only [mul_assoc]
    exact if_congr ⟨fun h => h.trans hc.symm, fun h => h.trans hc⟩ rfl rfl
  · intro w x
    unfold f
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun z => ?_
    simp only [show Equiv.mulLeft w z = w * z from rfl, Subgroup.coe_mul, mul_inv_rev, Subgroup.subtype_apply,
      mul_assoc, inv_mul_cancel_left, map_mul, Units.val_mul, mul_ite, mul_zero]
  · let t := Finset.univ.filter (fun z : Z => IsConj r (z.val⁻¹ * r))
    have ht : t.Nonempty := ⟨1, by simp [t]; exact ⟨1, by simp⟩⟩
    have hf : f r = (t.card : ℂ) := by
      unfold f
      rw [← Finset.sum_filter]
      calc
        _ = ∑ _z ∈ t, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have he := hr z⁻¹ (Finset.mem_filter.mp hz).2
          rw [map_inv, inv_eq_one] at he
          rw [he, Units.val_one]
        _ = _ := by simp
    rw [hf]
    exact_mod_cast ht.card_pos.ne'

/-- Every essential class is detected by an irreducible character with the required
central character. -/
theorem exists_trace_ne_zero (hZ : Z ≤ Subgroup.center E) {r : E} (hr : Essential Z χ r) :
    ∃ a : Label Z χ, trace a r ≠ 0 := by
  classical
  have := finite_irreducibleClass (G := E)
  let := Fintype.ofFinite (IrreducibleClass E)
  obtain ⟨f, hf, hfχ, hn⟩ := detecting_function hZ hr
  by_contra! h
  apply hn
  have he := congrFun (eq_sum_pairing_smul f hf) r
  rw [he, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ha : pairing (character a.val) f = 0
  · exact mul_eq_zero_of_left ha _
  · have hc := hasScalarCharacter_of_pairing_ne_zero Z.subtype (fun z => hZ z.property) χ f hfχ a ha
    exact mul_eq_zero_of_right _ (h ⟨a, hc⟩)

theorem essential_iff (hZ : Z ≤ Subgroup.center E) (hi : Function.Injective π) (r : E) :
    Essential Z χ r ↔ virtual π r ≠ 0 := by
  classical
  constructor
  · intro hr hv
    obtain ⟨a, ha⟩ := exists_trace_ne_zero hZ hr
    have h := DFunLike.congr_fun hv (π a)
    simp only [virtual, Finsupp.finsetSum_apply, Finsupp.single_apply, hi.eq_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finsupp.zero_apply, trace_inv] at h
    exact ha (map_eq_zero_iff _ (starRingEnd ℂ).injective |>.mp h)
  · intro h
    by_contra hr
    exact h (inessential π id hr).1

theorem characterExpansion : CharacterExpansionStatement.{u,v,w} := by
  intro E _ _ Z χ hZ P D π dual
  refine ⟨inversion π, fun r => ⟨fun z => translate π dual z r, fun _ h => conjugate π dual h,
    inessential π dual, fun hi => essential_iff π hZ hi r, weightedSum_eq π dual r,
    weightedSum_factored π dual r⟩⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
