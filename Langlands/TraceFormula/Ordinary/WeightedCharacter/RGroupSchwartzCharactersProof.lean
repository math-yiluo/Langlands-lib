import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzCharacters
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupCharactersProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.InvariantSchwartzProof

/-! # Recovering Schwartz characters from the twisted traces -/

open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w x

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {P : Type v} {Q : Type w} {V : Type x} [TopologicalSpace V] [AddCommGroup V] [Module ℂ V]

private theorem inverse_apply (π : Label Z χ → P) (t : P → ℂ) (L : E → V →L[ℂ] ℂ)
    (f : V) (h : ∀ r, L r f = Finsupp.lift ℂ ℂ P t (virtual π r)) (a : Label Z χ) :
    ((Fintype.card E : ℂ)⁻¹ • ∑ r : E, trace a r • L r) f = t (π a) := by
  have he := congrArg (Finsupp.lift ℂ ℂ P t) (inversion π a)
  rw [map_smul, map_sum] at he
  simp only [map_smul, ← h] at he
  simpa only [_root_.smul_apply, _root_.sum_apply, Finsupp.lift_apply,
    Finsupp.sum_single_index, zero_smul, one_smul] using he

private theorem virtual_apply (π : Label Z χ → P) (Θ : P → V →L[ℂ] ℂ) (f : V)
    (σ : Label Z χ → Q) (t : Q → ℂ) (h : ∀ a, Θ (π a) f = t (σ a)) (r : E) :
    InvariantSchwartz.virtualEval Θ (virtual π r) (InvariantSchwartz.projection Θ f) =
      Finsupp.lift ℂ ℂ Q t (virtual σ r) := by
  rw [InvariantSchwartz.virtualEval_projection]
  change Finsupp.lift ℂ ℂ P (fun p => Θ p f) (virtual π r) = _
  simp only [virtual, map_sum, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, h]

theorem schwartzCharacters : SchwartzCharactersStatement.{u,v,w,x} := by
  intro E _ _ Z χ G _ _ _ _ _ _ _ _ H _ _ _ ρ R B q C ζ Ξ σ μ _ μC _ _ _ _ _ ν D
  have h := schwartz E Z χ G H ρ R B q C ζ Ξ σ μ μC ν D
  let L (r : E) := (h r).choose
  have hL (r : E) := (h r).choose_spec.1
  have hA (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ))
      (hF : CentralLift.project μC ζ F = (f : G → ℂ)) : IsTraceClass (q.integrated μ F) := by
    have ht := (hL 1 f F hF).1
    rw [map_one] at ht
    exact ht
  have he (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ))
      (hF : CentralLift.project μC ζ F = (f : G → ℂ)) (r : E) :
      L r f = Finsupp.lift ℂ ℂ _ (fun p => p.character μ F) (virtual q.classes r) :=
    (hL r f F hF).2.trans (((integrated E Z χ G H ρ R B q μ F).2.1 (hA f F hF) r).2)
  refine ⟨L, hL, ?_, ?_⟩
  · intro a θ
    let T := (Fintype.card E : ℂ)⁻¹ • ∑ r : E, trace a r • L r
    have hT (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ))
        (hF : CentralLift.project μC ζ F = (f : G → ℂ)) :
        T f = (q.classes a).character μ F :=
      inverse_apply q.classes (fun p => p.character μ F) L f (he f F hF) a
    constructor
    · intro hθ
      have hu : L 1 + (θ - T) = L 1 := by
        refine (h 1).unique ?_ (hL 1)
        intro f F hF
        refine ⟨(hL 1 f F hF).1, ?_⟩
        rw [_root_.add_apply, _root_.sub_apply, (hθ f F hF).2,
          hT f F hF, sub_self, add_zero]
        exact (hL 1 f F hF).2
      exact sub_eq_zero.mp (add_eq_left.mp hu)
    · rintro rfl f F hF
      exact ⟨(integrated E Z χ G H ρ R B q μ F).1.mp (hA f F hF) a, hT f F hF⟩
  · intro P π Θ hΘ r
    refine (h r).unique (hL r) ?_
    intro f F hF
    refine ⟨(hL r f F hF).1, ?_⟩
    rw [ContinuousLinearMap.comp_apply, virtual_apply π Θ f q.classes
      (fun p => p.character μ F) (fun a => hΘ a f F hF) r, ← he f F hF r]
    exact (hL r f F hF).2

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
