import Langlands.Stabilization.TwistedElliptic.PeriodSpace
import Langlands.Endoscopy.LocalDuality.Components
import Mathlib.RepresentationTheory.Intertwining

/-! # Fixed logarithm classes and the moving torus -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.PeriodSpace

open Endoscopy.LocalDuality Representation Multiplicative

set_option autoImplicit false

variable {Γ M N A : Type*} [Group Γ] [AddCommGroup M] [AddCommGroup N] [AddCommGroup A]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} {ξ : Representation ℤ Γ A}
  (v : IntertwiningMap ρ τ)

/-- Precomposition on logarithm classes. -/
def pull (g : Γ) : Module.End ℤ (Space v.toLinearMap) :=
  (LinearMap.range ((integral M).comp (LinearMap.lcomp ℤ ℤ v.toLinearMap))).liftQ
    ((project v.toLinearMap).comp (LinearMap.lcomp ℤ ℂ (ρ g))) (by
      rintro _ ⟨χ, rfl⟩
      refine (project_eq_zero _ _).mpr ⟨χ.comp (τ g), ?_⟩
      apply LinearMap.ext
      intro x
      change (χ (τ g (v x)) : ℂ) = (χ (v (ρ g x)) : ℂ)
      rw [show v (ρ g x) = τ g (v x) from DFunLike.congr_fun (v.isIntertwining' g) x])

theorem pull_project (g : Γ) (l : Log M) :
    pull v g (project v.toLinearMap l) = project v.toLinearMap (l.comp (ρ g)) := rfl

/-- Classes fixed by precomposition with every group element. -/
def fixed : Submodule ℤ (Space v.toLinearMap) :=
  ⨅ g, LinearMap.ker (pull v g - LinearMap.id)

theorem mem_fixed (e : Space v.toLinearMap) :
    e ∈ fixed v ↔ ∀ g, pull v g e = e := by
  simp only [fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]

variable [Module.Free ℤ N]

theorem pull_move (g : Γ) (z : Points N) :
    pull v g (move v.toLinearMap z) = move v.toLinearMap (z.comp (τ g)) := by
  obtain ⟨l, rfl⟩ := exponential_surjective N z
  change pull v g (move v.toLinearMap (exponential N l)) =
    move v.toLinearMap (exponential N (l.comp (τ g)))
  rw [move_exponential, pull_project, move_exponential]
  exact congrArg (project v.toLinearMap) (congrArg l.comp (v.isIntertwining' g))

theorem move_mem_fixed (hv : Function.Injective (LinearMap.lcomp ℤ ℂ v.toLinearMap))
    (z : Points N) : move v.toLinearMap z ∈ fixed v ↔ ∀ g x, z (τ g x) = z x := by
  rw [mem_fixed]
  simp only [pull_move, (move_injective _ hv).eq_iff, LinearMap.ext_iff, LinearMap.comp_apply]

variable (ξ) in
/-- Write a point of the fixed dual in additive coordinates. -/
def coord : Additive (fixedDual ξ) →+ Points A where
  toFun z := (MonoidHom.toAdditiveRight z.toMul.val).toIntLinearMap
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl

variable (p : IntertwiningMap τ ξ)

/-- Pullback from the fixed dual of a quotient of `N` to the moving torus. -/
def fromFixed : Additive (fixedDual ξ) →+ Space v.toLinearMap :=
  (move v.toLinearMap).toAddMonoidHom.comp
    ((LinearMap.lcomp ℤ (Additive ℂˣ) p.toLinearMap).toAddMonoidHom.comp (coord ξ))

theorem fromFixed_apply (z : Additive (fixedDual ξ)) :
    fromFixed v p z = move v.toLinearMap ((coord ξ z).comp p.toLinearMap) := rfl

theorem fromFixed_injective (hv : Function.Injective (LinearMap.lcomp ℤ ℂ v.toLinearMap))
    (hp : Function.Surjective p) : Function.Injective (fromFixed v p) := by
  intro x y h
  rw [fromFixed_apply, fromFixed_apply] at h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply MonoidHom.ext
  intro a
  obtain ⟨b, hb⟩ := hp a.toAdd
  change x.toMul.val (ofAdd a.toAdd) = y.toMul.val (ofAdd a.toAdd)
  rw [← hb]
  exact congrArg Additive.toMul (LinearMap.congr_fun (move_injective _ hv h) b)

/-- Exactness of the two rows identifies the image on fixed points. -/
theorem mem_fromFixed_range (hv : Function.Injective (LinearMap.lcomp ℤ ℂ v.toLinearMap))
    (hp : Function.Surjective p) {S : Type*} [AddCommGroup S] (r : S →ₗ[ℤ] M)
    (hex : ∀ x, p x = 0 ↔ ∃ y, v (r y) = x) (e : Space v.toLinearMap) :
    e ∈ (fromFixed v p).range ↔
      e ∈ LinearMap.range (move v.toLinearMap) ⊓ fixed v ∧ (exp v.toLinearMap e).comp r = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [fromFixed_apply]
    let w := coord ξ z
    refine ⟨⟨⟨_, rfl⟩, (move_mem_fixed v hv _).mpr ?_⟩, ?_⟩
    · intro g x
      change w (p (τ g x)) = w (p x)
      rw [show p (τ g x) = ξ g (p x) from DFunLike.congr_fun (p.isIntertwining' g) x]
      exact congrArg Additive.ofMul (z.toMul.property g (p x))
    · change (exp v.toLinearMap (move v.toLinearMap (w.comp p.toLinearMap))).comp r = 0
      rw [exp_move]
      apply LinearMap.ext
      intro x
      change w (p (v (r x))) = 0
      rw [(hex _).mpr ⟨x, rfl⟩, map_zero]
  · rintro ⟨⟨⟨z, rfl⟩, hz⟩, he⟩
    rw [exp_move] at he
    have hk : LinearMap.ker p.toLinearMap ≤ LinearMap.ker z := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hex x).mp hx
      exact LinearMap.congr_fun he y
    let w := p.toLinearMap.liftOfSurjective hp ⟨z, hk⟩
    have hw (x : N) : w (p x) = z x := LinearMap.equivOfSurjective_apply _ _
    have hi : w.toAddMonoidHom.toMultiplicativeLeft ∈ fixedDual ξ := by
      intro g a
      obtain ⟨x, rfl⟩ := hp a
      change (w (ξ g (p x))).toMul = (w (p x)).toMul
      rw [← show p (τ g x) = ξ g (p x) from DFunLike.congr_fun (p.isIntertwining' g) x,
        hw, hw, (move_mem_fixed v hv z).mp hz g]
    refine ⟨Additive.ofMul ⟨_, hi⟩, ?_⟩
    exact congrArg (move v.toLinearMap) (LinearMap.ext hw : w.comp p.toLinearMap = z)

end Langlands.Stabilization.TwistedElliptic.PeriodSpace
