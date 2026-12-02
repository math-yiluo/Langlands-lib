import Langlands.WeilDeligne.InductionAlong

/-!
# Restriction of an induced representation along a group isomorphism

Let `e : Γ ≃* D` be a group isomorphism, `S` a subgroup of finite index of `D` and `B` a
representation of `S`. Restricting the induced representation `Ind_S^D B` along `e` gives the
representation of `Γ` induced from the subgroup `e⁻¹(S)`: functions `f` on `D` correspond to
the functions `f ∘ e` on `Γ`. `restrictInduceAlongEquiv` states this for `e⁻¹(S)` presented as
the range of an injective homomorphism `ι : Γ' →* Γ`, with `B` restricted along a homomorphism
`ψ : Γ' →* S` lifting `e ∘ ι`, in the form of `FiniteRepresentation.induceAlong`. The Library's
`Langlands.FiniteRepresentation.restrictInduceEquiv` (module
`Langlands.Global.Factors.RelativeWeilLocalEpsilon`) is the same construction for a subgroup of
`Γ` in place of the range of `ι`.
-/

noncomputable section

universe uK uΓ uD uΓ' uV

namespace Langlands.FiniteRepresentation

open InductionAlong

variable {K : Type uK} [Field K] {Γ : Type uΓ} {D : Type uD} {Γ' : Type uΓ'} [Group Γ] [Group D]
  [Group Γ']

/-- **Restriction of an induced representation along an isomorphism.** For `e : Γ ≃* D`, a
finite-index subgroup `S` of `D`, an injective `ι : Γ' →* Γ` with range `e⁻¹(S)` and
`ψ : Γ' →* S` with `ψ γ = e (ι γ)` in `D`, the restriction along `e` of `Ind_S^D B` is
equivalent to the representation induced along `ι` of `B` restricted along `ψ`, by
`f ↦ f ∘ e`. -/
def restrictInduceAlongEquiv (e : Γ ≃* D) (S : Subgroup D) [S.FiniteIndex] (ι : Γ' →* Γ)
    (hι : Function.Injective ι) [ι.range.FiniteIndex] (ψ : Γ' →* S)
    (hψ : ∀ γ, (ψ γ : D) = e (ι γ)) (hrange : ∀ γ, γ ∈ ι.range ↔ e γ ∈ S)
    (B : FiniteRepresentation.{uK, uD, uV} K S) :
    Equiv (restrict e.toMonoidHom (induce S B)) (induceAlong ι hι (restrict ψ B)) :=
  Representation.Equiv.mk
    { toFun := fun f ↦ ⟨fun γ ↦ f.1 (e γ), fun r γ ↦ by
        have hr : (ψ (rangeInverse ι hι r) : D) = e r := by
          rw [hψ, apply_rangeInverse]
        change f.1 (e ((r : Γ) * γ)) = B.representation (ψ (rangeInverse ι hι r)) (f.1 (e γ))
        rw [map_mul, ← hr]
        exact f.2 _ _⟩
      invFun := fun g ↦ ⟨fun d ↦ g.1 (e.symm d), fun s d ↦ by
        have hs : e.symm s ∈ ι.range := (hrange _).mpr (by simp)
        have hr : ψ (rangeInverse ι hι ⟨e.symm s, hs⟩) = s := by
          apply Subtype.ext
          rw [hψ, apply_rangeInverse]
          simp
        change g.1 (e.symm ((s : D) * d)) = B.representation s (g.1 (e.symm d))
        rw [map_mul]
        have := g.2 ⟨e.symm s, hs⟩ (e.symm d)
        change g.1 (e.symm s * e.symm d) =
          B.representation (ψ (rangeInverse ι hι ⟨e.symm s, hs⟩)) (g.1 (e.symm d)) at this
        rw [this, hr]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ Subtype.ext (funext fun d ↦ by simp)
      right_inv := fun g ↦ Subtype.ext (funext fun γ ↦ by simp) }
    (fun γ ↦ by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change f.1 (e x * e γ) = f.1 (e (x * γ))
      rw [map_mul])

end Langlands.FiniteRepresentation
