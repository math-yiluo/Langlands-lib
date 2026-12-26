import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupPacket
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupMatrixUnitsProof

/-! # Irreducibility and separation by the self-intertwining algebra -/

noncomputable section

universe u v w

open Langlands.Analysis Langlands.FiniteRep.VirtualCharacter

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {G : Type v} [Group G] {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)}

private abbrev diagUnit (R : E →* (H →L[ℂ] H)) (a : Label Z χ) :=
  unitOp R a (firstCopy a) (firstCopy a)

omit [Fintype E] in
private theorem central_term (B : IntertwiningBasis Z χ ρ R) (a : Label Z χ)
    (i : Copies a) (z : Z) : matrix a z.val i i • R z.val = 1 := by
  have hz : (rep a.val).ρ z.val = (χ z : ℂ) • 1 := LinearMap.ext (a.property z)
  simp only [matrix, hz, map_smul, LinearMap.toMatrix_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, B.inverse, smul_smul,
    mul_inv_cancel₀ (χ z).ne_zero, one_smul]

private theorem diagUnit_ne_zero (B : IntertwiningBasis Z χ ρ R) (a : Label Z χ) :
    diagUnit R a ≠ 0 := by
  classical
  let i := firstCopy a
  let f : E → (H →L[ℂ] H) := fun g => matrix a g i i • R g
  have hr : ratio a ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (Nat.zero_lt_of_lt i.isLt))) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  intro h
  change ratio a • (∑ g : E, f g) = 0 at h
  have hs := (smul_eq_zero.mp h).resolve_left hr
  rw [← Fintype.sum_subtype_add_sum_subtype (fun g => g ∈ Z) f] at hs
  let M := Submodule.span ℂ (R '' (Z : Set E)ᶜ)
  have hpart : (∑ z : {g : E // g ∈ Z}, f z.val) ∈ M := by
    rw [eq_neg_of_add_eq_zero_left hs]
    apply M.neg_mem
    exact M.sum_mem fun g _ => M.smul_mem _ (Submodule.subset_span ⟨g, g.property, rfl⟩)
  have hconst (z : {g : E // g ∈ Z}) : f z.val = 1 := central_term B a i z
  simp only [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hpart
  exact B.independent ((M.smul_mem_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hpart)

private theorem space_ne_bot (B : IntertwiningBasis Z χ ρ R) (a : Label Z χ) :
    constituent R a ≠ ⊥ := by
  have hm := (matrixUnits E Z χ B.central _ R B.inverse).2.2.1
  intro h
  apply diagUnit_ne_zero B a
  apply ContinuousLinearMap.ext
  intro x
  have hx : diagUnit R a x ∈ constituent R a := by
    change (diagUnit R a * diagUnit R a) x = diagUnit R a x
    rw [diagUnit, hm, ite_eq_left rfl]
  rwa [h, Submodule.mem_bot] at hx

private theorem invariant (B : IntertwiningBasis Z χ ρ R) (a : Label Z χ)
    (g : G) (x : H) (hx : x ∈ constituent R a) : ρ g x ∈ constituent R a := by
  change diagUnit R a x = x at hx
  change diagUnit R a (ρ g x) = ρ g x
  conv_rhs => rw [← hx]
  simp only [diagUnit, unitOp, smul_apply, sum_apply,
    B.commutes, map_smul, map_sum]

private theorem entry (B : IntertwiningBasis Z χ ρ R) (a b : Label Z χ) (g : E) :
    ∃ c : ℂ, diagUnit R a * (R g * diagUnit R b) = c • diagUnit R b ∧ (a ≠ b → c = 0) := by
  obtain ⟨_, ha, hm, hn, _⟩ := matrixUnits E Z χ B.central _ R B.inverse
  unfold diagUnit
  rw [ha, Finset.mul_sum]
  by_cases h : a = b
  · subst b
    refine ⟨dualEntry a g (firstCopy a) (firstCopy a), ?_, fun h => (h rfl).elim⟩
    rw [Finset.sum_eq_single (firstCopy a)]
    · rw [mul_smul_comm, hm, ite_eq_left rfl]
    · intro j _ hj
      rw [mul_smul_comm, hm, ite_eq_right (Ne.symm hj), smul_zero]
    · simp
  · refine ⟨0, ?_, fun _ => rfl⟩
    simp only [mul_smul_comm, hn a b h, smul_zero, Finset.sum_const_zero, zero_smul]

private theorem corner (B : IntertwiningBasis Z χ ρ R) (a b : Label Z χ)
    (A : H →L[ℂ] H) (hA : ∀ g x, A (ρ g x) = ρ g (A x)) :
    ∃ c : ℂ, diagUnit R a * (A * diagUnit R b) = c • diagUnit R b ∧ (a ≠ b → c = 0) := by
  have h := B.span A hA
  clear hA
  induction h using Submodule.span_induction with
  | mem A h => obtain ⟨g, rfl⟩ := h; exact entry B a b g
  | zero => exact ⟨0, by simp, fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hc'⟩ := hx
    obtain ⟨d, hd, hd'⟩ := hy
    refine ⟨c + d, ?_, fun h => by rw [hc' h, hd' h, add_zero]⟩
    rw [add_mul, mul_add, hc, hd, add_smul]
  | smul t x _ hx =>
    obtain ⟨c, hc, hc'⟩ := hx
    refine ⟨t * c, ?_, fun h => by rw [hc' h, mul_zero]⟩
    rw [smul_mul_assoc, mul_smul_comm, hc, smul_smul]

private theorem corner_action (B : IntertwiningBasis Z χ ρ R) (a b : Label Z χ)
    (A : H →L[ℂ] H) (hA : ∀ g x, A (ρ g x) = ρ g (A x)) :
    ∃ c : ℂ, (∀ x ∈ constituent R b, A x ∈ constituent R a → A x = c • x) ∧
      (a ≠ b → c = 0) := by
  obtain ⟨c, hc, hz⟩ := corner B a b A hA
  refine ⟨c, ?_, hz⟩
  intro x hx hy
  change diagUnit R b x = x at hx
  change diagUnit R a (A x) = A x at hy
  have he := congrArg (fun F : H →L[ℂ] H => F x) hc
  change diagUnit R a (A (diagUnit R b x)) = c • diagUnit R b x at he
  rwa [hx, hy] at he

variable [CompleteSpace H]

private theorem irreducible_space (B : IntertwiningBasis Z χ ρ R)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (a : Label Z χ) :
    IsIrreducibleSubrepresentation ρ (constituent R a) := by
  refine ⟨ContinuousLinearMap.isClosed_eqLocus (diagUnit R a) (ContinuousLinearMap.id ℂ H),
    space_ne_bot B a, invariant B a, ?_⟩
  intro W hW hclosed hinv
  let : CompleteSpace W := hclosed.isComplete.completeSpace_coe
  obtain ⟨c, hc, _⟩ := corner_action B a a W.starProjection (starProjection_map_comm ρ hρ hinv)
  by_cases h : W = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hn⟩ := W.ne_bot_iff.mp h
  have he := hc x (hW hx) (hW (W.starProjection_apply_mem x))
  have h1 : c = 1 := by
    apply smul_left_injective ℂ hn
    change c • x = (1 : ℂ) • x
    rw [← he, W.starProjection_eq_self_iff.mpr hx, one_smul]
  right
  refine le_antisymm hW fun y hy => W.starProjection_eq_self_iff.mp ?_
  rw [hc y hy (hW (W.starProjection_apply_mem y)), h1, one_smul]

omit [CompleteSpace H] in
private theorem unit_vector (B : IntertwiningBasis Z χ ρ R) (a : Label Z χ) :
    ∃ x : constituent R a, ‖x‖ = 1 := by
  obtain ⟨x, hx, h⟩ := (constituent R a).ne_bot_iff.mp (space_ne_bot B a)
  let y : constituent R a := ⟨x, hx⟩
  have hy : y ≠ 0 := fun he => h (congrArg Subtype.val he)
  exact ⟨(‖y‖⁻¹ : ℂ) • y, norm_smul_inv_norm hy⟩

variable [TopologicalSpace G]

private theorem classes_injective (B : IntertwiningBasis Z χ ρ R) (q : Packet Z χ ρ R) :
    Function.Injective q.classes := by
  intro a b hab
  obtain ⟨e, he⟩ := (UnitaryClass.ofModel_eq_iff (q.model a) (q.model b)).mp hab
  let F : constituent R a →L[ℂ] constituent R b := e.toContinuousLinearEquiv.toContinuousLinearMap
  let P := (constituent R a).orthogonalProjectionOnto
  let A : H →L[ℂ] H := (constituent R b).subtypeL.comp (F.comp P)
  have hA : ∀ g x, A (ρ g x) = ρ g (A x) := by
    intro g x
    have hp : P (ρ g x) = (q.model a).act g (P x) := by
      apply Subtype.ext
      exact starProjection_map_comm ρ q.isometry (invariant B a) g x
    change (F (P (ρ g x)) : H) = ρ g (F (P x))
    rw [hp]
    exact congrArg Subtype.val (he g (P x))
  obtain ⟨c, hc, hz⟩ := corner_action B b a A hA
  by_contra h
  have hax := hc (q.point a) (q.point a).property (F (P (q.point a))).property
  rw [hz (Ne.symm h), zero_smul] at hax
  have heq : e (q.point a) = 0 := by
    apply Subtype.ext
    change (F ((constituent R a).orthogonalProjectionOnto (q.point a)) : H) = 0 at hax
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hax
    exact hax
  have hn := e.norm_map (q.point a)
  rw [heq, norm_zero] at hn
  exact zero_ne_one (hn.trans (q.norm_point a))

theorem packet : PacketStatement.{u, v, w} := by
  intro E _ _ Z χ G _ _ H _ _ _ ρ R hρ hc B
  choose point norm_point using unit_vector B
  let q : Packet Z χ ρ R := ⟨hρ, hc, irreducible_space B hρ, point, norm_point⟩
  refine ⟨q, classes_injective B q, ?_⟩
  intro C ζ hζ a
  apply (UnitaryClass.ofModel_hasCharacter (q.model a) ζ).mpr
  exact fun z x => Subtype.ext (hζ z x.val)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
