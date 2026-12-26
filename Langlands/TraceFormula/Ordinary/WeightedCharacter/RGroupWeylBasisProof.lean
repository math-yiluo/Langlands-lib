import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylBasis
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupQuotientProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCoverProof

/-! # Independence and spanning for the lifted self-intertwiners -/

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

section

variable {Q E : Type u} [Group Q] [Group E] {η : CentralTwoCocycle Q ℂˣ}
  (s : Splitting η E) {V : Type w} [AddCommGroup V] [Module ℂ V]
  (A : Q → Module.End ℂ V) (R : Representation ℂ E V)
  (hR : ∀ e, R e = (s.ξ e : ℂ)⁻¹ • A (s.p e))

include hR in
private theorem span_lift :
    Submodule.span ℂ (Set.range A) ≤ Submodule.span ℂ (Set.range R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  obtain ⟨e, rfl⟩ := s.surjective r
  have he : R e ∈ Submodule.span ℂ (Set.range R) := Submodule.subset_span ⟨e, rfl⟩
  rw [hR e] at he
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (Units.ne_zero _))).mp he

include hR in
private theorem independent_lift (hi : LinearIndependent ℂ A) (h1 : A 1 = 1) :
    (1 : Module.End ℂ V) ∉ Submodule.span ℂ (R '' (s.p.ker : Set E)ᶜ) := by
  have hn := hi.notMem_span_image (s := ({1} : Set Q)ᶜ) (x := 1) (by simp)
  rw [h1] at hn
  apply mt _ hn
  apply IsConcreteLE.le_iff.mp (Submodule.span_le.mpr ?_)
  rintro _ ⟨e, he, rfl⟩
  rw [hR]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s.p e, he, rfl⟩)

end

theorem weylBasis : WeylBasisStatement.{u,v,w} := by
  classical
  intro W _ _ G _ V _ _ _ ρ b U hc hs hd
  let : Nontrivial b.NormedCarrier := inferInstanceAs (Nontrivial V)
  let : Fintype U.R := Fintype.ofFinite _
  obtain ⟨_, _, ht, h⟩ := quotient W b.NormedCarrier U
  refine ⟨ht, ?_⟩
  intro t
  obtain ⟨he, η, hη, _, hn, _⟩ := h t
  have hi : LinearIndependent ℂ (U.op ∘ t.rep) := by
    rw [linearIndependent_iff_card_le_finrank_span, Set.finrank, he, ← Nat.card_eq_fintype_card]
    exact hd
  obtain ⟨hE, hl⟩ := cover.{u,w} U.R η
  refine ⟨hi, η, hη, hE, ?_⟩
  intro E _ _ s
  obtain ⟨hξ, hl'⟩ := hl E s
  obtain ⟨L, hL, _⟩ := hl' b.NormedCarrier
  have h1 : (U.op ∘ t.rep) 1 = 1 := by rw [Function.comp_apply, t.one, U.one]
  let A : Projective η b.NormedCarrier := ⟨U.op ∘ t.rep, h1, hη⟩
  let R := (L A).val
  have hR (r : E) : R r = (s.ξ r : ℂ)⁻¹ • U.op (t.rep (s.p r)) := hL A r
  refine ⟨R, ⟨s.central, ?_, ?_, ?_, ?_, ?_⟩, hR⟩
  · intro z
    refine (hR z.val).trans ?_
    rw [show s.p z.val = 1 from z.property, t.one, U.one]
    rfl
  · intro r
    apply (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (R r)).mp
    intro x
    rw [hR, LinearMap.smul_apply, norm_smul, norm_inv, hξ hn, inv_one, one_mul, U.norm]
  · intro r g x
    change R r (ρ g x) = ρ g (R r x)
    rw [hR]
    exact (congrArg (fun v : V => (s.ξ r : ℂ)⁻¹ • v) (hc (t.rep (s.p r)) g x)).trans
      (map_smul (ρ g) (s.ξ r : ℂ)⁻¹ (U.op (t.rep (s.p r)) x)).symm
  · intro D hD
    apply span_lift s (U.op ∘ t.rep) R hR
    rw [he]
    exact hs D hD
  · exact independent_lift s (U.op ∘ t.rep) R hR hi h1

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
