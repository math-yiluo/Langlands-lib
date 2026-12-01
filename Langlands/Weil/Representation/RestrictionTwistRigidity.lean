import Langlands.Weil.Representation.Twist
import Langlands.Weil.Representation.Restriction
import Langlands.Weil.Representation.Predicates
import Langlands.Representation.CyclicRestriction

/-! # Twists that fix a representation with irreducible restriction -/

noncomputable section

set_option autoImplicit false

universe uG uH uV

namespace Langlands.FiniteRepresentation

variable {G : Type uG} {H : Type uH} [Group G] [Group H]

/-- Let `A` be a finite-dimensional complex representation of `G` whose restriction along
`ι : H → G` is irreducible, and let `χ` be a character of `G` trivial on the image of `ι`.
If `A` is equivalent to its twist by `χ`, then `χ` is trivial. -/
theorem eq_one_of_equiv_twist_of_isIrreducible_restrict (ι : H →* G)
    (A : FiniteRepresentation.{0, uG, uV} ℂ G) (hA : (restrict ι A).IsIrreducible)
    (χ : G →* ℂˣ) (hχ : ∀ x, χ (ι x) = 1) (e : Equiv A (twist χ A)) : χ = 1 := by
  change Representation.Equiv A.representation (Langlands.twist χ A.representation) at e
  have hint (g : G) (v : A) :
      e (A.representation g v) = (χ g : ℂ) • A.representation g (e v) :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  let T : (restrict ι A).representation.IntertwiningMap (restrict ι A).representation :=
    { toLinearMap := (e.toLinearMap : A →ₗ[ℂ] A)
      isIntertwining' := fun x => by
        ext v
        have h := hint (ι x) v
        rw [hχ, Units.val_one, one_smul] at h
        exact h }
  obtain ⟨c, hc⟩ := CyclicRestriction.end_eq_smul_one _ hA T
  have he (v : A) : e v = c • v := LinearMap.congr_fun hc v
  have hnt : Nontrivial A :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) (restrict ι A).representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hv
    have h0 : e v = e 0 := by rw [he, zero_smul, map_zero]
    exact e.injective h0
  ext g
  have hw : A.representation g v ≠ 0 := by
    intro h0
    apply hv
    rw [← Representation.inv_self_apply A.representation g v, h0, map_zero]
  have key := hint g v
  rw [he, he, map_smul, smul_smul] at key
  have h2 : ((χ g : ℂ) * c - c) • A.representation g v = 0 := by
    rw [sub_smul, ← key, sub_self]
  have h3 : ((χ g : ℂ) - 1) * c = 0 := by
    rw [sub_mul, one_mul]
    exact (smul_eq_zero.mp h2).resolve_right hw
  rw [MonoidHom.one_apply, Units.val_one]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hc0)

end Langlands.FiniteRepresentation
